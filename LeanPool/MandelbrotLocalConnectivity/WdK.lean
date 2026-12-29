/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WdJ
public import LeanPool.MandelbrotLocalConnectivity.PtR
public import LeanPool.MandelbrotLocalConnectivity.WdH
public import LeanPool.MandelbrotLocalConnectivity.WdI

/-!
# Package G of `Bounds-blueprint.md`, last part: `Growth`

`DL-frame.md`, 2.1: **`w_l ≤ 2π Δ^l` for all `c ∈ E_b`, with `Δ` depending on `b` only.**
* `It b x l`: `x` has the itinerary `l`, with satellite letters of period `≤ b`; `cb_cpt`: these
  `x` form a compact set;
* `Stp m c x q q₂`: the copy of `{G_x < 2^{-m}}` around `K_q(c)`, `c = τ x`, which misses the
  petals of the next level in the other petals of level one; `exists_stp`: one `m` for all `x` of
  the compact set;
* `Ind`: the annulus around the bush of level `l` in a disk that misses the other bushes;
  `Ind.zero`, `Ind.succ`: its width grows at most by the factor `m` from a level to the next;
* `growth : Growth`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Wd
open MLC.FinOrb MLC.CoverFacts MLC.Rg NoWanderingDomains
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.Tun (Po Co Tuned Kn HRes q4)
open MLC.LitRen (SameOrb)
open MLC.Pt (Cont hER ac_image)
open MLC.PBw (Lit Bu)
open MLC.Delay (Om mem_Om)

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Petals of two levels -/

section
variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

lemma kn_nest (C : Nc.Chain c N n t t' ρ y) {j l : ℕ} (h0 : 1 ≤ j) (h1 : j ≤ l)
    (h2 : l ≤ N) : Kn c (n l) ⊆ Kn c (n j) := by
  induction l, h1 using Nat.le_induction with
  | base => exact Subset.rfl
  | succ l hl ih =>
    have C' := chain_le C (M := l + 1) (by omega) (by omega)
    have h3 := bsh_sub C' (by omega) 0
    rw [show l + 1 - 1 = l from rfl, Nat.zero_mod, iterate_zero, image_id] at h3
    refine Subset.trans (fun z hz => h3 ?_) (ih (by omega))
    exact mem_bsh.2 ⟨0, ⟨(lvl_facts C').2.2.1, by simp⟩, by simpa using hz⟩

/-- **a petal of the first level misses the petals of the second level in the other petals**
-/
lemma petal_disj (C : Nc.Chain c 2 n t t' ρ y) {j : ℕ} (hj : ¬n 1 ∣ j) :
    Disjoint (Kn c (n 1)) ((f c)^[j] '' Kn c (n 2)) :=
  by
  have C1 := chain_le C (M := 1) le_rfl (by omega)
  obtain ⟨-, -, hp, -, -, -, a6⟩ := lvl_facts C1
  have hp2 : 1 < n 1 := by have := (C.lt 0 (by omega)).1; rwa [C.zero] at this
  refine disjoint_left.2 fun z h1 h2 => ?_
  have h3 : z ∈ (f c)^[j % n 1] '' Kn c (n 1) :=
    bsh_sub C le_rfl j ((mem_bsh' C).2 ⟨j, rfl, h2⟩)
  have hne : 0 ≠ j % n 1 := fun h => hj (Nat.dvd_of_mod_eq_zero h.symm)
  obtain ⟨-, h4⟩ := lit_meet C1 hp (Nat.mod_lt _ hp) hne (z := z) (by simpa using h1) h3
  rw [iterate_zero, id] at h4
  have h5 : f c z = z :=
    by
    have := (a6 1 0).2 (by rw [show (1 : ℕ) - 1 = 0 from rfl, C.zero])
    rw [← h4] at this; simpa using this
  have h6 : z ∈ (f c)^[j + 1] '' Kn c (n 2) := by
    obtain ⟨x, hx, e⟩ := h2; exact ⟨x, hx, by rw [iterate_succ_apply', e, h5]⟩
  obtain ⟨k, ⟨k1, k2⟩, k3⟩ := mem_bsh.1 ((mem_bsh' C).2 ⟨j, rfl, h2⟩)
  obtain ⟨k', ⟨k1', k2'⟩, k3'⟩ := mem_bsh.1 ((mem_bsh' C).2 ⟨j + 1, rfl, h6⟩)
  rw [show 2 - 1 = 1 from rfl] at k2 k2'
  have h7 : j % n 1 = (j + 1) % n 1 :=
    by
    by_cases h : k = k'
    · rw [← k2, ← k2', h]
    · rw [← k2, ← k2']; exact (lit_meet C k1 k1' h k3 k3').1
  have h8 : (j + 1) ≡ j [MOD n 1] := h7.symm
  have h9 : 1 ≡ 0 [MOD n 1] := Nat.ModEq.add_left_cancel' j h8
  have := Nat.modEq_zero_iff_dvd.1 h9
  exact absurd (Nat.le_of_dvd one_pos this) (by omega)

/-- the bush of a level, as a union over all indices -/
lemma mem_bsh0 (C : Nc.Chain c N n t t' ρ y) {l : ℕ} (hl : l < N) {z : ℂ} :
    z ∈ Bsh c (n l) (n (l + 1)) 0 ↔ ∃ k, n l ∣ k ∧ z ∈ (f c)^[k] '' Kn c (n (l + 1)) :=
  by
  have C' := chain_le C (M := l + 1) (by omega) (by omega)
  have h := mem_bsh' C' (i := 0) (z := z)
  rw [show l + 1 - 1 = l from rfl] at h
  rw [h]
  simp only [Nat.zero_mod, Nat.dvd_iff_mod_eq_zero]

lemma bsh_zero (C : Nc.Chain c N n t t' ρ y) {l : ℕ} (hl : l < N) :
    Bsh c (n l) (n (l + 1)) 0 ⊆ {z | Gr c z = 0} :=
  by
  have := chain_pos C hl
  obtain ⟨H, -, -⟩ := level_cyc C hl
  have hc : IsCompact (⋃ i : ZMod (n l), Bsh c (n l) (n (l + 1)) i.val) :=
    isCompact_iUnion fun i => (H.cont i).cpt
  exact fun z hz =>
    ArmWire.Gr_zero_of_inv one_pos hc
      (fun w hw => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hw
        exact mem_iUnion.2 ⟨j + 1, H.cyc j ▸ mem_image_of_mem _ hj⟩)
      z (mem_iUnion.2 ⟨0, by rwa [ZMod.val_zero]⟩)

lemma petal_zero (C : Nc.Chain c N n t t' ρ y) {l : ℕ} (hl : l < N) (j : ℕ) :
    (f c)^[j] '' Kn c (n (l + 1)) ⊆ {z | Gr c z = 0} :=
  by
  rintro _ ⟨x, hx, rfl⟩
  have h1 : Gr c x = 0 :=
    bsh_zero C hl ((mem_bsh0 C hl).2 ⟨0, dvd_zero _, by simpa using hx⟩)
  change Gr c _ = 0
  rw [Gr_iter, h1, mul_zero]
end

/-! ## 2. The itineraries -/

/-- `x` has the itinerary `l`, whose letters are satellite letters of period at most `b` -/
structure It (b : ℕ) (x : M) (l : ℕ → (𝕋).P) : Prop where
  itin : (𝕋).Itin x l
  sat : ∀ k, (𝕋).satellite (l k)
  le : ∀ k, (𝕋).period (l k) ≤ b

/-- the letters -/
def Lt (b : ℕ) : Set (𝕋).P := {i | (𝕋).satellite i ∧ (𝕋).period i ≤ b}

lemma lt_fin (b : ℕ) : (Lt b).Finite :=
  by
  have S := Tn.sys Tn.dht
  have h : (⋃ p ∈ Icc 1 b, {c : ℂ | (f c)^[p] 0 = 0}).Finite :=
    (finite_Icc 1 b).biUnion fun p hp => MilS.centers_finite hp.1
  refine
    Set.Finite.of_finite_image (f := fun i => (((𝕋).τ i ⟨0, zero_mem_M⟩ : M) : ℂ))
      (h.subset ?_) fun i _ j _ e => ?_
  · rintro _ ⟨i, hi, rfl⟩
    have h2 := (𝕋).two_le_period i
    refine
      mem_biUnion (show (𝕋).period i ∈ Icc 1 b from ⟨by omega, hi.2⟩)
        (Tn.hres_center (by omega) ((S.tu i).cls ⟨0, zero_mem_M⟩ (Or.inl fun e => ?_)))
    have h1 : (0 : ℂ) = 1 / 4 := congrArg Subtype.val e
    norm_num at h1
  · by_contra hij
    exact disjoint_left.1 ((𝕋).disj i j hij) ⟨_, rfl⟩ ⟨_, (Subtype.ext e).symm⟩

/-- the parameters with words of length `n` -/
def Cn (b : ℕ) : ℕ → Set M
  | 0 => univ
  | n + 1 => ⋃ i ∈ Lt b, (𝕋).τ i '' Cn b n

lemma cn_cpt (b n : ℕ) : IsCompact (Cn b n) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  induction n with
  | zero => exact isCompact_univ
  | succ n ih => exact (lt_fin b).isCompact_biUnion fun i _ => ih.image ((𝕋).cont i)

lemma cn_iff {b n : ℕ} {x : M} :
    x ∈ Cn b n ↔ ∃ w : List (𝕋).P, w.length = n ∧ (∀ i ∈ w, i ∈ Lt b) ∧ x ∈ (𝕋).copy w := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => ⟨[], rfl, by simp, x, rfl⟩, fun _ => mem_univ _⟩
  | succ n ih =>
    simp only [Cn, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨i, hi, y, hy, rfl⟩
      obtain ⟨w, w1, w2, z, rfl⟩ := ih.1 hy
      exact ⟨i :: w, by simp [w1], by simpa using ⟨hi, w2⟩, z, rfl⟩
    · rintro ⟨w, w1, w2, z, rfl⟩
      rcases w with _ | ⟨i, w⟩
      · simp at w1
      · exact
          ⟨i, w2 i (by simp), (𝕋).comp w z,
            ih.2 ⟨w, by simpa using w1, fun j hj => w2 j (by simp [hj]), z, rfl⟩, rfl⟩

/-- the parameters with an itinerary -/
def Cb (b : ℕ) : Set M := {x | ∃ l, It b x l}

theorem cb_cpt (b : ℕ) : IsCompact (Cb b) :=
  by
  have h : Cb b = ⋂ n, Cn b n := by
    ext x; rw [mem_iInter]; constructor
    · rintro ⟨l, h⟩ n
      exact
        cn_iff.2
          ⟨(𝕋).pre l n, by simp, fun i hi => by
            obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
            exact ⟨h.sat k, h.le k⟩, h.itin n⟩
    · intro h
      choose w w1 w2 w3 using fun n => cn_iff.1 (h n)
      have hinf : (𝕋).InfRen x :=
        infinite_of_injective_forall_mem (f := w) (fun a b e => by rw [← w1 a, e, w1]) w3
      obtain ⟨l, hl⟩ := hinf.exists_itin
      have hk : ∀ k, l k ∈ Lt b := fun k =>
        by
        have e : w (k + 1) = (𝕋).pre l (k + 1) :=
          by
          have hlen : (w (k + 1)).length = ((𝕋).pre l (k + 1)).length := by rw [w1]; simp
          rcases (𝕋).prefix_or_prefix (w3 (k + 1)) (hl (k + 1)) with h | h
          · exact h.eq_of_length hlen
          · exact (h.eq_of_length hlen.symm).symm
        refine w2 (k + 1) _ ?_
        rw [e]; exact List.mem_map.2 ⟨k, by simp, rfl⟩
      exact ⟨l, hl, fun k => (hk k).1, fun k => (hk k).2⟩
  rw [h]
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  exact (isClosed_iInter fun n => (cn_cpt b n).isClosed).isCompact

section
variable {b : ℕ} {x : M} {l : ℕ → (𝕋).P}

lemma pre_succ (l : ℕ → (𝕋).P) (n : ℕ) :
    (𝕋).pre l (1 + n) = l 0 :: (𝕋).pre (fun k => l (1 + k)) n := by
  rw [(𝕋).pre_add]; simp [TuningData.pre]

lemma lvl_succ (l : ℕ → (𝕋).P) (n : ℕ) :
    (𝕋).lvlPeriod l (n + 1) = (𝕋).period (l 0) * (𝕋).lvlPeriod (fun k => l (1 + k)) n := by
  rw [Nat.add_comm, Lit.lvl_eq, pre_succ, Lit.wp_cons, Lit.lvl_eq]

lemma lvl_one (l : ℕ → (𝕋).P) : (𝕋).lvlPeriod l 1 = (𝕋).period (l 0) := by
  simp [TuningData.lvlPeriod]

lemma It.shift (h : It b x l) : ∃ d, (𝕋).τ (l 0) d = x ∧ It b d fun k => l (1 + k) :=
  by
  obtain ⟨d, h1, h2⟩ := Wr.shift 1 h.itin
  exact
    ⟨d, by rw [← h1]; simp [TuningData.pre, TuningData.comp], h2, fun k => h.sat _, fun k =>
      h.le _⟩

/-- a letter before an itinerary -/
def pro (i : (𝕋).P) (l : ℕ → (𝕋).P) : ℕ → (𝕋).P
  | 0 => i
  | k + 1 => l k

lemma pro_shift (i : (𝕋).P) (l : ℕ → (𝕋).P) : (fun k => pro i l (1 + k)) = l := by
  funext k; rw [Nat.add_comm]; rfl

lemma It.cons (h : It b x l) {i : (𝕋).P} (hi : i ∈ Lt b) : It b ((𝕋).τ i x) (pro i l) := by
  refine ⟨fun n => ?_, fun k => ?_, fun k => ?_⟩
  · rcases n with _ | n
    · exact ⟨_, rfl⟩
    · obtain ⟨y, hy⟩ := h.itin n
      rw [Nat.add_comm, pre_succ, pro_shift]
      exact ⟨y, by rw [← hy]; rfl⟩
  · rcases k with _ | k
    · exact hi.1
    · exact h.sat k
  · rcases k with _ | k
    · exact hi.2
    · exact h.le k

lemma It.ne (h : It b x l) : x ≠ q4 := by
  obtain ⟨d, h1, -⟩ := h.shift
  rintro rfl
  exact (Tn.sys Tn.dht).ne_quarter (l 0) d (congrArg Subtype.val h1)

/-- the levels are determined by the periods -/
lemma lvl_uniq (hl : (𝕋).Itin x l) {n : ℕ → ℕ} (h0 : n 0 = 1) (h1 : StrictMono n)
    (h2 : renPeriods x = range fun k => n (k + 1)) : n = (𝕋).lvlPeriod l :=
  by
  have hm := Wr.lvl_mono l
  have e : (fun k => n (k + 1)) = fun k => (𝕋).lvlPeriod l (k + 1) :=
    (StrictMono.range_inj_of_wellFoundedLT (fun a b hab => h1 (Nat.succ_lt_succ hab))
          (fun a b hab => hm (Nat.succ_lt_succ hab))).1
      (h2.symm.trans (Ck.periods_eq hl))
  funext k
  rcases k with _ | k
  · rw [h0]; simp [TuningData.lvlPeriod]
  · exact congrFun e k

lemma It.chain (h : It b x l) :
    ∃ t t' ρ y, ∀ N, 1 ≤ N → Nc.Chain (x : ℂ) N ((𝕋).lvlPeriod l) t t' ρ y :=
  by
  have S := Tn.sys Tn.dht
  have L := Ck.out.ren
  have hinf : (renPeriods x).Infinite := by
    rw [Ck.periods_eq h.itin]; exact
      infinite_range_of_injective ((Wr.lvl_mono l).injective.comp (add_left_injective 1))
  obtain ⟨n, t, t', ρ, y, h1, h2, h3⟩ :=
    Rg.exists_chain hinf (Wr.satFrom_zero S Tn.dht L h.itin h.sat)
  exact ⟨t, t', ρ, y, lvl_uniq h.itin (h3 1 le_rfl).zero h1 h2 ▸ h3⟩

/-- the parameter of a level, with its data -/
lemma It.dat (h : It b x l) (n : ℕ) :
    ∃ (y : M) (U V N : Set ℂ) (ψ : ℂ → ℂ) (β : ℂ),
      Lev.Dat Btt.Rb x ((𝕋).lvlPeriod l (n + 1)) y U V N ψ β :=
  by
  have S := Tn.sys Tn.dht
  obtain ⟨d, h1, h2⟩ := Wr.shift (n + 1) h.itin
  have hd : d ≠ q4 :=
    It.ne (b := b) (l := fun k => l (n + 1 + k)) ⟨h2, fun k => h.sat _, fun k => h.le _⟩
  obtain ⟨t, t', P, T, -⟩ := S.word Tn.dht ((𝕋).pre l n) (l n)
  have hp : (𝕋).pre l (n + 1) = (𝕋).pre l n ++ [l n] := by
    simp [TuningData.pre, List.range_succ]
  rw [← hp, ← Lit.lvl_eq] at P T
  obtain ⟨U, V, N, ψ, β, D, -⟩ :=
    Tn.hdat_all P T (y := d) (.inl fun e => hd (Subtype.ext e))
  rw [h1] at D
  exact ⟨d, U, V, N, ψ, β, D.dat⟩
end

/-! ## 3. One step -/

/-- the copy of `{G_x < 2^{-m}}` around `K_q(c)` -/
def Stp (m : ℕ) (c x : ℂ) (q q₂ : ℕ) : Prop :=
  ∃ (h : ℂ ≃ₜ ℂ) (Φ : ℂ → ℂ),
    Centers.Qc m h ∧
      DifferentiableOn ℂ Φ (ball 0 1) ∧
        InjOn Φ (ball 0 1) ∧
          (∀ u,
              h u ∈ Om x m →
                u ∈ ball (0 : ℂ) 1 ∧
                  Φ u ∈ Om c m ∧
                    (∀ j, ¬q ∣ j → Φ u ∉ (f c)^[j] '' Kn c (q * q₂)) ∧
                      ∃ u', h u' = f x (h u) ∧ Φ u' = (f c)^[q] (Φ u)) ∧
            ∀ p,
              2 ≤ p →
                ∀ (y : M) U V N ψ β,
                  Lev.Dat Btt.Rb x p y U V N ψ β → Φ '' (h ⁻¹' Kn x p) = Kn c (q * p)

/-- the copy of a word of two letters -/
lemma word2 (i j : (𝕋).P) :
    ∃ s s' r σ,
      Po ((𝕋).period i * (𝕋).period j) s s' r ∧
        Tuned ((𝕋).period i * (𝕋).period j) s s' r σ ∧ ∀ y, σ y = (𝕋).τ i ((𝕋).τ j y) :=
  by
  obtain ⟨s, s', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht [i] j
  have e : (𝕋).wordPeriod ([i] ++ [j]) = (𝕋).period i * (𝕋).period j := by
    simp [TuningData.wordPeriod]
  rw [e] at P T
  exact ⟨s, s', _, _, P, T, fun y => rfl⟩

lemma near_green {g : M → ℂ} (hg : Continuous g) {Z : Set ℂ} (hZ : IsCompact Z) {y₀ : M}
    (h : ∀ z ∈ Z, Gr (g y₀) z < 1) : ∀ᶠ y in 𝓝 y₀, ∀ z ∈ Z, Gr (g y) z < 1 :=
  HC.tube hZ (P := fun (y : M) z => Gr (g y) z < 1) fun z hz =>
    by
    have h1 : Continuous fun q : M × ℂ => Gr (g q.1) q.2 :=
      Continuous.comp (g := fun x : ℂ × ℂ => Gr x.1 x.2) (f := fun q : M × ℂ =>
        (g q.1, q.2)) LitRen.Gr_joint ((hg.comp continuous_fst).prodMk continuous_snd)
    have h2 := (h1.tendsto (y₀, z)).eventually (gt_mem_nhds (h z hz))
    rwa [nhds_prod_eq] at h2

lemma near_petal {g : M → ℂ} (hg : Continuous g) {Z : Set ℂ} (hZ : IsCompact Z) {n : ℕ}
    {s s' : ℝ} {r : ℂ} (P : Po n s s' r) (hco : ∀ y, g y ∈ Co n s s' r) {y₀ : M}
    (hne : g y₀ ≠ r) (hK : IsCompact (Kn (g y₀) n)) {A : Set ℕ} (hA : A.Finite)
    (h : ∀ k ∈ A, ∀ z ∈ Kn (g y₀) n, (f (g y₀))^[k] z ∉ Z) :
    ∀ᶠ y in 𝓝 y₀, ∀ k ∈ A, ∀ z ∈ Kn (g y) n, (f (g y))^[k] z ∉ Z :=
  by
  refine (eventually_all_finite hA).2 fun k hk => ?_
  have hO : IsOpen {p : ℂ × ℂ | (f p.1)^[k] p.2 ∉ Z} :=
    hZ.isClosed.isOpen_compl.preimage (Tn.joint k)
  obtain ⟨u, v, u1, u2, u3, u4, u5⟩ :=
    generalized_tube_lemma (s := {g y₀}) (t := Kn (g y₀) n) isCompact_singleton hK hO
      (by
        rintro ⟨a, z⟩ ⟨ha, hz⟩
        obtain rfl := mem_singleton_iff.1 ha
        exact h k hk z hz)
  have h1 : Tendsto g (𝓝 y₀) (𝓝[Co n s s' r] (g y₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hg.tendsto y₀, .of_forall hco⟩
  filter_upwards [h1.eventually (Tn.semi _ _ _ _ P _ (hco y₀) hne v u2 u4),
    (hg.tendsto y₀).eventually (u1.mem_nhds (u3 rfl))] with y h2 h3 z hz
  exact u5 (mk_mem_prod h3 (h2 hz))

/-- **near one parameter** -/
theorem stp_near {b : ℕ} {i j : (𝕋).P} (hi : i ∈ Lt b) (hj : j ∈ Lt b) {y₀ : M} (hy₀ : y₀ ∈ Cb b) :
    ∃ a : ℕ, ∀ᶠ y in 𝓝 y₀, y ∈ Cb b → ∀ m ≥ a, Stp m ((𝕋).τ i ((𝕋).τ j y) : M) ((𝕋).τ j y : M)
        ((𝕋).period i) ((𝕋).period j) := by
  have S := Tn.sys Tn.dht
  set q := (𝕋).period i with hq
  set q₂ := (𝕋).period j with hq₂
  have hq2 : 2 ≤ q := (𝕋).two_le_period i
  -- the chain of a parameter with the letters `i`, `j`
  have hch : ∀ y ∈ Cb b, ∃ n t t' ρ v, Nc.Chain (((𝕋).τ i ((𝕋).τ j y) : M) : ℂ) 2 n t t' ρ v ∧ n 1
      = q ∧ n 2 = q * q₂ := fun y hy => by
    obtain ⟨l, hl⟩ := hy
    obtain ⟨t, t', ρ, v, h⟩ := ((hl.cons hj).cons hi).chain
    refine ⟨_, t, t', ρ, v, h 2 (by omega), lvl_one _, ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, lvl_succ, pro_shift, lvl_one]; rfl
  obtain ⟨n, t, t', ρ, v, C, n1, n2⟩ := hch y₀ hy₀
  have hx₀ : (𝕋).τ j y₀ ≠ q4 := fun e => S.ne_quarter j y₀ (congrArg Subtype.val e)
  set c₀ : ℂ := (((𝕋).τ i ((𝕋).τ j y₀) : M) : ℂ) with hc₀
  have hcpt : IsCompact (Kn c₀ (q * q₂)) := by
    rw [← n2]
    obtain ⟨-, -, -, ⟨K, T⟩, -⟩ := lvl_facts C
    exact T.cpt
  have hfin : {k | k < q * q₂ ∧ ¬ q ∣ k}.Finite := (finite_lt_nat (q * q₂)).subset fun k hk => hk.1
  -- the neighbourhood
  set N₀ : Set ℂ := {z | Gr c₀ z < 1} ∩ ⋂ k ∈ {k | k < q * q₂ ∧ ¬ q ∣ k}, ((f c₀)^[k]
      '' Kn c₀ (q * q₂))ᶜ with hN₀
  have oN : IsOpen N₀ := (isOpen_lt (Delay.Gr_continuous c₀) continuous_const).inter
    (hfin.isOpen_biInter fun k _ => (hcpt.image (Pseudo.f_iter_diff c₀
        k).continuous).isClosed.isOpen_compl)
  have kN : Kn c₀ q ⊆ N₀ := fun z hz => by
    refine ⟨?_, mem_iInter₂.2 fun k hk h => ?_⟩
    · have h1 : Gr c₀ z = 0 := petal_zero C (l := 0) (by omega) 0 (by rw [n1]; simpa using hz)
      change Gr c₀ z < 1; rw [h1]; exact one_pos
    · refine disjoint_left.1 (petal_disj C (j := k) (by rw [n1]; exact hk.2)) (by rwa [n1])
        (by rwa [n2])
  obtain ⟨K, δ, Z, hδ, hZ, hZN, hev⟩ := local_copy (S.po i) (S.tu i) hx₀ oN kN
  have ev0 := ((𝕋).cont j).continuousAt.eventually hev
  have hcont : Continuous fun y : M => (((𝕋).τ i ((𝕋).τ j y) : M) : ℂ) :=
      continuous_subtypeVal.comp (((𝕋).cont i).comp ((𝕋).cont j))
  -- the Green function on `Z`
  have ev1 := near_green hcont hZ (y₀ := y₀) fun z hz => (hZN hz).1
  -- the petals of level two
  obtain ⟨s, s', r₂, σ, P₂, T₂, hσ⟩ := word2 i j
  have hco : ∀ y : M, (((𝕋).τ i ((𝕋).τ j y) : M) : ℂ) ∈ Co (q * q₂) s s' r₂ :=
      fun y => by rw [← T₂.img, ← hσ]; exact mem_image_of_mem _ (mem_range_self y)
  have hne : c₀ ≠ r₂ := fun e => by
    obtain ⟨l, hl⟩ := hy₀
    rw [hc₀, ← hσ, ← T₂.root] at e
    exact hl.ne (T₂.inj (Subtype.ext e))
  have ev2 := near_petal hcont hZ P₂ hco (y₀ := y₀) hne hcpt hfin fun k hk z hz h => mem_iInter₂.1
      (hZN h).2 k hk (mem_image_of_mem _ hz)
  -- the number
  obtain ⟨a₁, ha₁⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨a₂, ha₂⟩ := exists_nat_ge K
  refine ⟨max (2 * a₁) a₂, ?_⟩
  filter_upwards [ev0, ev1, ev2] with y e0 e1 e2 hy m hm
  obtain ⟨h, Φ, D⟩ := e0
  set c : ℂ := (((𝕋).τ i ((𝕋).τ j y) : M) : ℂ) with hc
  set x : ℂ := (((𝕋).τ j y : M) : ℂ) with hx
  have m1 : 2 * a₁ ≤ m := (le_max_left _ _).trans hm
  have m2 : K ≤ m := ha₂.trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hOm : ∀ {c z : ℂ}, z ∈ Om c m ↔ Gr c z < (1 / 2) ^ m := fun {c z} => by
    rw [mem_Om, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
  have small : ∀ k, (1 / 2 : ℝ) ^ (a₁ + k) < δ := fun k => by
    refine lt_of_le_of_lt ?_ ha₁; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  -- several steps
  have key : ∀ k u, Gr x (h u) < (1 / 2) ^ (a₁ + k) → Gr c (Φ u) < (1 / 2) ^ (q * k) := fun k => by
    induction k with
    | zero => intro u hu; simpa using e1 _ (D.maps u (hu.trans (small 0)))
    | succ k ih =>
      intro u hu
      obtain ⟨u', w1, w2⟩ := D.dyn u (hu.trans (small _))
      have h1 := ih u' (by rw [w1, Gr_f]; rw [← add_assoc, pow_succ] at hu; linarith)
      rw [w2, Gr_iter] at h1
      rw [mul_add, mul_one, pow_add]
      have p : (0 : ℝ) < 2 ^ q := by positivity
      have p' : (1 / 2 : ℝ) ^ q = 1 / 2 ^ q := by rw [one_div, inv_pow, one_div]
      rw [p', mul_one_div, lt_div_iff₀ p]; linarith
  obtain ⟨n', s₁, s₁', ρ', v', C', n1', n2'⟩ := hch y hy
  refine ⟨h, Φ, fun R R' e e' h1 h2 h3 h4 h5 h6 h7 => ?_, D.diff, D.inj, fun u hu => ?_, D.kn⟩
  · obtain ⟨g1, g2⟩ := qc_of_geo D.qc R R' e e' h1 h2 h3 h4 h5 h6 h7
    exact ⟨g1.trans (mul_le_mul_of_nonneg_right m2 (Real.log_pos h2).le), g2.trans
        (mul_le_mul_of_nonneg_right m2 (Real.log_pos h1).le)⟩
  · rw [hOm] at hu
    obtain ⟨k, hk⟩ : ∃ k, m = a₁ + k := ⟨m - a₁, by omega⟩
    rw [hk] at hu
    have hu' := hu.trans (small k)
    refine ⟨D.near u hu', ?_, fun r hr h1 => ?_, D.dyn u hu'⟩
    · rw [hOm]
      refine (key k u hu).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
      calc m ≤ 2 * k := by omega
        _ ≤ q * k := Nat.mul_le_mul_right _ hq2
    · obtain ⟨-, d1, d2, ⟨K', T⟩, -⟩ := lvl_facts C'
      rw [show 2 - 1 = 1 from rfl, n1', n2'] at d1
      rw [n2'] at d2 T
      rw [Rg.image_mod T.cyc] at h1
      obtain ⟨z, hz, e⟩ := h1
      exact e2 (r % (q * q₂)) ⟨Nat.mod_lt _ d2, fun h => hr ((Nat.dvd_mod_iff d1).1 h)⟩
          z hz (e ▸ D.maps u hu')

/-- **one number for all parameters** -/
theorem exists_stp (b : ℕ) :
    ∃ m : ℕ,
      1 ≤ m ∧
        ∀ i ∈ Lt b,
          ∀ j ∈ Lt b,
            ∀ y ∈ Cb b,
              Stp m ((𝕋).τ i ((𝕋).τ j y) : M) ((𝕋).τ j y : M) ((𝕋).period i)
                ((𝕋).period j) :=
  by
  have h :
    ∀ i ∈ Lt b,
      ∀ j ∈ Lt b,
        ∀ᶠ m : ℕ in atTop,
          ∀ y ∈ Cb b,
            Stp m ((𝕋).τ i ((𝕋).τ j y) : M) ((𝕋).τ j y : M) ((𝕋).period i) ((𝕋).period j) :=
    fun i hi j hj =>
    by
    obtain ⟨a, ha⟩ :
      ∃ a : ℕ,
        ∀ y ∈ Cb b,
          y ∈ Cb b →
            ∀ m ≥ a,
              Stp m ((𝕋).τ i ((𝕋).τ j y) : M) ((𝕋).τ j y : M) ((𝕋).period i)
                ((𝕋).period j) :=
      by
      refine
        (cb_cpt b).induction_on (p := fun s =>
          ∃ a : ℕ,
            ∀ y ∈ s,
              y ∈ Cb b →
                ∀ m ≥ a,
                  Stp m ((𝕋).τ i ((𝕋).τ j y) : M) ((𝕋).τ j y : M) ((𝕋).period i)
                    ((𝕋).period j))
          ⟨0, by simp⟩ ?_ ?_ ?_
      · rintro s t hst ⟨a, ha⟩; exact ⟨a, fun y hy => ha y (hst hy)⟩
      · rintro s t ⟨a, ha⟩ ⟨a', ha'⟩
        refine ⟨max a a', fun y hy h m hm => ?_⟩
        rcases hy with hy | hy
        · exact ha y hy h m ((le_max_left _ _).trans hm)
        · exact ha' y hy h m ((le_max_right _ _).trans hm)
      · intro y₀ hy₀
        obtain ⟨a, ha⟩ := stp_near hi hj hy₀
        exact ⟨_, mem_nhdsWithin_of_mem_nhds ha, a, fun y hy => hy⟩
    filter_upwards [eventually_ge_atTop a] with m hm y hy using ha y hy hy m hm
  obtain ⟨m, h1, h2⟩ :=
    ((eventually_ge_atTop 1).and
        ((eventually_all_finite (lt_fin b)).2 fun i hi =>
          (eventually_all_finite (lt_fin b)).2 fun j hj => h i hi j hj)).exists
  exact ⟨m, h1, h2⟩

/-! ## 4. The induction -/

/--
the annulus around the bush of level `l`, in a disk that misses the other bushes of the level
-/
def Ind (m l : ℕ) (x : ℂ) (n : ℕ → ℕ) (w : ℝ) : Prop :=
  ∃ (O : Set ℂ) (H : ℝ) (P : ℂ → ℂ),
    IsOpen O ∧
      O ⊆ Om x m ∧
        Bsh x (n l) (n (l + 1)) 0 ⊆ O ∧
          AC (Bsh x (n l) (n (l + 1)) 0) (O \ Bsh x (n l) (n (l + 1)) 0) P H ∧
            1 / H ≤ w ∧ ∀ j, ¬n l ∣ j → Disjoint O ((f x)^[j] '' Kn x (n (l + 1)))

lemma om_of_zero {x z : ℂ} {m : ℕ} (h : Gr x z = 0) : z ∈ Om x m := by rw [mem_Om, h]; positivity

/-- a homeomorphism and a holomorphic injective map transport an annulus -/
lemma ac_push {B O : Set ℂ} {P : ℂ → ℂ} {H κ : ℝ} (hκ : 1 ≤ κ) {h : ℂ ≃ₜ ℂ}
    (hq : Centers.Qc κ h) {Φ : ℂ → ℂ} (h1 : DifferentiableOn ℂ Φ (ball 0 1))
    (h2 : InjOn Φ (ball 0 1)) (cB : Cont B) (hO : IsOpen O) (hBO : B ⊆ O)
    (A : AC B (O \ B) P H) (hb : h ⁻¹' O ⊆ ball (0 : ℂ) 1) :
    ∃ P' H',
      AC (Φ '' (h ⁻¹' B)) (Φ '' (h ⁻¹' O) \ Φ '' (h ⁻¹' B)) P' H' ∧ 1 / H' ≤ κ * (1 / H) :=
  by
  have e : ∀ s, h ⁻¹' s = h.symm '' s := fun s => (h.symm.image_eq_preimage_symm s).symm
  have c' : Cont (h ⁻¹' B) := by
    rw [e]
    refine
      ⟨cB.cpt.image h.symm.continuous, cB.conn.image _ h.symm.continuous.continuousOn, ?_,
        cB.ntr.image h.symm.injective⟩
    rw [← image_compl_eq h.symm.bijective];
    exact cB.full.image _ h.symm.continuous.continuousOn
  obtain ⟨φ, Θ, X⟩ := hER _ c'.cpt c'.conn c'.full c'.ntr
  have hY : (h ⁻¹' B ∪ (h ⁻¹' O)ᶜ)ᶜ = h ⁻¹' (O \ B) := by
    rw [compl_union, compl_compl, inter_comm]; rfl
  have hP : IsConnected (O \ B) :=
    by
    have : O \ B = P '' S H :=
      Subset.antisymm (fun y hy => by obtain ⟨z, hz, e⟩ := A.surj y hy; exact ⟨z, hz, e⟩)
        A.maps.image_subset
    rw [this];
    exact
      ⟨⟨_, mem_image_of_mem _ (mid_mem A.h_pos)⟩,
        (convex_S H).isPreconnected.image _ A.diff.continuousOn⟩
  obtain ⟨P₀, H₀, A₀⟩ :=
    exists_AC Uz.planeUnif X c'.cpt c'.ntr (hO.preimage h.continuous).isClosed_compl
      (disjoint_compl_right_iff_subset.2 (preimage_mono hBO))
      (by rw [hY, e]; exact hP.image _ h.symm.continuous.continuousOn)
      (by rw [hY]; exact isBounded_ball.subset ((preimage_mono sdiff_subset).trans hb))
  rw [hY] at A₀
  have h3 : H ≤ κ * H₀ :=
    ac_qc hκ hq.symm A (by rw [← e, ← e]; exact A₀) disjoint_sdiff_right
  have A₁ :=
    ac_image A₀ isOpen_ball
      (union_subset ((preimage_mono hBO).trans hb) ((preimage_mono sdiff_subset).trans hb))
      h1 h2
  rw [preimage_sdiff, (h2.mono hb).image_sdiff_subset (preimage_mono hBO)] at A₁
  refine ⟨_, H₀, A₁, ?_⟩
  have p := A.h_pos; have p₀ := A₀.h_pos
  rw [mul_one_div, div_le_div_iff₀ p₀ p]; linarith

section
variable {b : ℕ} {x : M} {l : ℕ → (𝕋).P}

lemma It.cont (h : It b x l) (k : ℕ) :
    Cont (Bsh (x : ℂ) ((𝕋).lvlPeriod l k) ((𝕋).lvlPeriod l (k + 1)) 0) :=
  by
  obtain ⟨t, t', ρ, y, C⟩ := h.chain
  have C := C (k + 1) (by omega)
  have := chain_pos C (Nat.lt_succ_self k)
  have h1 := (level_cyc C (Nat.lt_succ_self k)).1.cont 0
  rwa [ZMod.val_zero] at h1

lemma Ind.zero (h : It b x l) (m : ℕ) : Ind m 0 x ((𝕋).lvlPeriod l) (2 * π * 2 ^ m) :=
  by
  obtain ⟨t, t', ρ, y, C⟩ := h.chain
  have h0 := bsh_zero (C 1 le_rfl) (l := 0) one_pos
  obtain ⟨H, Q, A, hH⟩ := gr_ac x.property m (h.cont 0) h0
  refine
    ⟨Om x m, H, Q, Delay.isOpen_Om _ _, Subset.rfl, fun z hz => om_of_zero (h0 hz), A, hH,
      fun j hj => (hj ?_).elim⟩
  rw [(C 1 le_rfl).zero]; exact one_dvd _

/-- **the next level** -/
theorem Ind.succ {m : ℕ} (hm : 1 ≤ m)
    (hS :
      ∀ i ∈ Lt b,
        ∀ j ∈ Lt b,
          ∀ y ∈ Cb b,
            Stp m ((𝕋).τ i ((𝕋).τ j y) : M) ((𝕋).τ j y : M) ((𝕋).period i) ((𝕋).period j))
    (h : It b x l) {d : M} (hd : (𝕋).τ (l 0) d = x) (h' : It b d fun k => l (1 + k)) {k : ℕ}
    {w : ℝ} (hI : Ind m k d ((𝕋).lvlPeriod fun k => l (1 + k)) w) :
    Ind m (k + 1) x ((𝕋).lvlPeriod l) (m * w) :=
  by
  obtain ⟨y, hy, hy'⟩ := h'.shift
  have hy0 : (𝕋).τ (l 1) y = d := hy
  have hs := hS (l 0) ⟨h.sat 0, h.le 0⟩ (l 1) ⟨h.sat 1, h.le 1⟩ y ⟨_, hy'⟩
  rw [hy0, hd] at hs
  obtain ⟨g, Φ, g1, g2, g3, g4, g5⟩ := hs
  obtain ⟨O, H, P, o1, o2, o3, A, o4, o5⟩ := hI
  have en :
    ∀ k,
      (𝕋).lvlPeriod l (k + 1) = (𝕋).period (l 0) * (𝕋).lvlPeriod (fun k => l (1 + k)) k :=
    lvl_succ l
  have en1 : (𝕋).lvlPeriod (fun k => l (1 + k)) 1 = (𝕋).period (l 1) := lvl_one _
  have hcont := h'.cont k
  obtain ⟨t, t', ρ, v, C⟩ := h.chain
  obtain ⟨s, s', σ, v', C'⟩ := h'.chain
  have hdat := h'.dat k
  generalize (𝕋).lvlPeriod (fun k => l (1 + k)) = n' at *
  set q := (𝕋).period (l 0) with hq
  have hn2 : 2 ≤ n' (k + 1) := ((C' (k + 1) (by omega)).po k (by omega)).two_le
  have hb : g ⁻¹' O ⊆ ball (0 : ℂ) 1 := fun u hu => (g4 u (o2 hu)).1
  have hz : ∀ j u, g u ∈ (f d)^[j] '' Kn d (n' (k + 1)) → g u ∈ Om d m := fun j u hu =>
    om_of_zero
      (petal_zero (C' (k + 1) (by omega)) (Nat.lt_succ_self k) j hu)
        -- the petals
  have hpet :
    ∀ j,
      Φ '' (g ⁻¹' ((f d)^[j] '' Kn d (n' (k + 1)))) =
        (f x)^[q * j] '' Kn x (q * n' (k + 1)) :=
    fun j => by
    induction j with
    | zero =>
      obtain ⟨z, U, V, N, ψ, β, D⟩ := hdat
      simpa using g5 _ hn2 z U V N ψ β D
    | succ j
      ih =>
      rw [iterate_succ', image_comp, mul_add, mul_one, Nat.add_comm (q * j), iterate_add,
        image_comp, ← ih]
      ext z; constructor
      · rintro ⟨u, ⟨a, ha, e⟩, rfl⟩
        have hga : g (g.symm a) = a := g.apply_symm_apply a
        obtain ⟨-, -, -, u', w1, w2⟩ := g4 (g.symm a) (hz j _ (by rwa [hga]))
        rw [hga, e] at w1
        rw [g.injective w1] at w2
        exact ⟨_, ⟨g.symm a, by rwa [mem_preimage, hga], rfl⟩, w2.symm⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        obtain ⟨-, -, -, u', w1, w2⟩ := g4 u (hz j _ hu)
        exact
          ⟨u', ⟨g u, hu, w1.symm⟩, w2⟩
            -- the bush
  have hB :
    Φ '' (g ⁻¹' Bsh d (n' k) (n' (k + 1)) 0) =
      Bsh x ((𝕋).lvlPeriod l (k + 1)) ((𝕋).lvlPeriod l (k + 1 + 1)) 0 :=
    by
    ext z
    rw [mem_bsh0 (C (k + 2) (by omega)) (l := k + 1) (by omega), en (k + 1), en k]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨j, j1, j2⟩ := (mem_bsh0 (C' (k + 1) (by omega)) (l := k) (by omega)).1 hu
      exact ⟨q * j, Nat.mul_dvd_mul_left _ j1, by rw [← hpet]; exact ⟨u, j2, rfl⟩⟩
    · rintro ⟨r, ⟨j, rfl⟩, hz⟩
      rw [mul_assoc, ← hpet] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      exact
        ⟨u,
          (mem_bsh0 (C' (k + 1) (by omega)) (l := k) (by omega)).2
            ⟨_, dvd_mul_right _ _, hu⟩,
          rfl⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨P', H', A', hH'⟩ := ac_push hm' g1 g2 g3 hcont o1 o3 A hb
  rw [hB] at A'
  refine
    ⟨Φ '' (g ⁻¹' O), H', P', Chains.open_image g2 g3 (o1.preimage g.continuous) hb, ?_, ?_,
      A', hH'.trans (mul_le_mul_of_nonneg_left o4 (by positivity)), fun r hr => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact (g4 u (o2 hu)).2.1
  · rw [← hB]; exact image_mono (preimage_mono o3)
  · by_cases hqr : q ∣ r
    · obtain ⟨j, rfl⟩ := hqr
      have hj : ¬n' k ∣ j := fun h => hr (by rw [en]; exact Nat.mul_dvd_mul_left _ h)
      rw [en, ← hpet]
      refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ ⟨a, ha, e⟩
      rw [mem_preimage, g3 (g4 a (hz j a ha)).1 (hb hu) e] at ha
      exact disjoint_left.1 (o5 j hj) hu ha
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ h1
      refine (g4 u (o2 hu)).2.2.1 r hqr (image_mono ?_ h1)
      have h2 :=
        kn_nest (C (k + 2) (by omega)) (j := 2) (l := k + 2) (by omega) (by omega) le_rfl
      rwa [show (𝕋).lvlPeriod l 2 = q * (𝕋).period (l 1) by rw [← en1]; exact en 1] at h2
end

theorem exists_ind (b : ℕ) :
    ∃ m : ℕ,
      1 ≤ m ∧
        ∀ k (x : M) l, It b x l → Ind m k x ((𝕋).lvlPeriod l) (2 * π * 2 ^ m * m ^ k) :=
  by
  obtain ⟨m, hm, hS⟩ := exists_stp b
  refine ⟨m, hm, fun k => ?_⟩
  induction k with
  | zero => intro x l h; simpa using Ind.zero h m
  | succ k ih =>
    intro x l h
    obtain ⟨d, hd, h'⟩ := h.shift
    have := Ind.succ hm hS h hd h' (ih d _ h')
    rwa [show (m : ℝ) * (2 * π * 2 ^ m * m ^ k) = 2 * π * 2 ^ m * m ^ (k + 1) by ring] at
      this

/-! ## 5. `Growth` -/

/-- the width at level `l` is at most the width of the annulus -/
lemma wat_le {b : ℕ} {x : M} {l : ℕ → (𝕋).P} (h : It b x l) {m k : ℕ} {w v : ℝ}
    (hI : Ind m k x ((𝕋).lvlPeriod l) v) (hw : Wat x ((𝕋).lvlPeriod l) k w) : w ≤ v :=
  by
  obtain ⟨O, H, P, o1, o2, o3, A, o4, o5⟩ := hI
  obtain ⟨t, t', ρ, y, C⟩ := h.chain
  have C := C (k + 1) (by omega)
  have := chain_pos C (Nat.lt_succ_self k)
  obtain ⟨-, e1, e2⟩ := level_cyc C (Nat.lt_succ_self k)
  obtain ⟨g, Q, A', rfl⟩ := hw
  rw [e2] at A'
  have hBL :
    Bsh (x : ℂ) ((𝕋).lvlPeriod l k) ((𝕋).lvlPeriod l (k + 1)) 0 ⊆
      Lit x ((𝕋).lvlPeriod l (k + 1)) :=
    by rw [e1]; intro z hz; exact mem_iUnion.2 ⟨0, by rwa [ZMod.val_zero]⟩
  have h1 : H ≤ g :=
    by
    refine collar_le A' hBL A.h_pos A.diff (fun z hz => ?_) A.period A.low A.inj A.onto
    obtain ⟨a1, a2⟩ := A.maps hz
    refine ⟨?_, fun h => ?_⟩
    · have := o2 a1
      rw [mem_Om] at this
      exact this.trans_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp))
    · simp only [PBw.Lit, mem_iUnion, exists_prop] at h
      obtain ⟨j, -, hj⟩ := h
      by_cases hd : (𝕋).lvlPeriod l k ∣ j
      · exact a2 ((mem_bsh0 C (Nat.lt_succ_self k)).2 ⟨j, hd, hj⟩)
      · exact disjoint_left.1 (o5 j hd) a1 hj
  exact (one_div_le_one_div_of_le A.h_pos h1).trans o4

/-- a parameter with levels has an itinerary -/
lemma Lvs.it {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (H : Lvs b c n t t' ρ y) : ∃ l, It b ⟨c, H.mem⟩ l ∧ n = (𝕋).lvlPeriod l :=
  by
  have S := Tn.sys Tn.dht
  have L := Ck.out.ren
  have hinf : (renPeriods c).Infinite := by
    rw [H.per]
    exact infinite_range_of_injective (H.mono.injective.comp (add_left_injective 1))
  obtain ⟨l, hl⟩ := (Wr.infRen_of (c := ⟨c, H.mem⟩) L hinf).exists_itin
  have e := lvl_uniq hl H.zero H.mono H.per
  refine ⟨l, ⟨hl, fun k => ?_, fun k => ?_⟩, e⟩
  · have C := H.ch (k + 1) (by omega)
    obtain ⟨j, j1, -, j3⟩ :=
      Wr.level_of S Tn.dht L hl (C.po k (by omega)) (C.mem k (by omega)).1
    rw [e] at j1
    have : k + 1 = j + 1 := (Wr.lvl_mono l).injective j1
    obtain rfl : k = j := by omega
    exact j3.1 (C.sat k (by omega))
  · have h1 := H.le k
    rw [e, (𝕋).lvlPeriod_succ, mul_comm] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by have := H.pos k; rwa [e] at this)

/-- **`w_l ≤ 2π Δ^l`** (`DL-frame.md`, 2.1) -/
theorem growth : Growth := fun b => by
  obtain ⟨m, hm, hI⟩ := exists_ind b
  have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  refine ⟨2 ^ m * m, by positivity, fun c n t t' ρ y H k w hw => ?_⟩
  obtain ⟨l, h, rfl⟩ := H.it
  rcases k with _ | k
  · have := wat_le h (Ind.zero h 0) hw
    simpa using this
  · refine (wat_le h (hI (k + 1) _ _ h) hw).trans ?_
    rw [mul_pow, mul_assoc (2 * π)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    exact le_self_pow₀ h2 (by omega)

end MLC.Wd
