/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch54AcceptedRecords
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch54RecordInjection
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Nullity of streams compressed relative to a fixed oracle

Becher, Carton and Heiber, *Finite-state independence*,
Theory of Computing Systems 62 (2018), Theorem 5.4.

For a fixed oracle and a fixed compressor, the finite-prefix record bound
makes every fixed-deficit exceptional limsup null. A countable union over
deficits then shows that accepted streams with compression ratio below one
form a null set.
-/

@[expose] public section



namespace Agafonov.Becher

open MeasureTheory Filter
open scoped ENNReal

open Classical in
/-- The finite family of accepted prefixes at the specified primary and output cutoffs. -/
private noncomputable def prefixFamily {b : ℕ} (C : Transducer b 2)
    (y : ℕ → Fin b) (j M k : ℕ) :
    Finset (Fin (j * (k + M)) → Fin b) :=
  Finset.univ.filter
    (fun u => u ∈ acceptedPrefixes C y (j * (k + M)) ((j - 1) * (k + M)))

open Classical in
/-- The cylinder event associated with a fixed deficit and a given multiple of its denominator. -/
private noncomputable def deficitEvents {b : ℕ} (C : Transducer b 2) (y : ℕ → Fin b)
    (j M : ℕ) : ℕ → Set (ℕ → Fin b) :=
  fun k => prefixCylinderUnion (prefixFamily C y j M k)

open Classical in
/-- The real-valued geometric majorant for the measures of the preceding cylinder events. -/
private noncomputable def prefixMajorant {b : ℕ} (C : Transducer b 2)
    (K j M k : ℕ) : ℝ :=
  (C.size : ℝ) * ((K * (j * (k + M)) + 1 : ℕ) : ℝ) *
    ((b : ℝ)⁻¹) ^ (k + M)

open Classical in
/-- The number of selected prefixes is bounded by the assumed record count. -/
private theorem prefixFamily_card_bound {b : ℕ} (C : Transducer b 2)
    (y : ℕ → Fin b) (K M j : ℕ) (hj : 3 ≤ j)
    (hbound : ∀ n N : ℕ, M ≤ n →
      (acceptedPrefixes C y n N).ncard ≤ C.size * (K * n + 1) * b ^ N)
    (k : ℕ) :
    (prefixFamily C y j M k).card ≤
      C.size * (K * (j * (k + M)) + 1) * b ^ ((j - 1) * (k + M)) := by
  let A := prefixFamily C y j M k
  let hfin : (acceptedPrefixes C y (j * (k + M)) ((j - 1) * (k + M))).Finite :=
    Set.toFinite _
  have hto : hfin.toFinset = A := by
    ext u
    simp [A, prefixFamily]
  have hcardEq :
      A.card = (acceptedPrefixes C y (j * (k + M)) ((j - 1) * (k + M))).ncard := by
    calc
      A.card = hfin.toFinset.card := by rw [hto]
      _ = _ := (Set.ncard_eq_toFinset_card _ hfin).symm
  have hjpos : 1 ≤ j := by omega
  have hM : M ≤ j * (k + M) := by
    calc
      M ≤ k + M := by omega
      _ = 1 * (k + M) := by simp
      _ ≤ j * (k + M) := Nat.mul_le_mul_right _ hjpos
  exact hcardEq.le.trans (hbound (j * (k + M)) ((j - 1) * (k + M)) hM)

open Classical in
/-- A successful transition changes each input cursor by either zero or one. -/
private theorem next_pos_bounds {b ℓ : ℕ} (M : Transducer b ℓ)
    {x : Fin ℓ → ℕ → Fin b} {c d : Config M}
    (h : M.next x c = some d) (j : Fin ℓ) :
    c.pos j ≤ d.pos j ∧ d.pos j ≤ c.pos j + 1 := by
  unfold Transducer.next at h
  cases hs : M.step c.state (fun i => x i.1 (c.pos i.1)) with
  | none =>
      simp [hs] at h
  | some r =>
      have heq : (⟨r.1,
          fun k => if k ∈ M.mask c.state then c.pos k + 1 else c.pos k,
          c.out ++ r.2⟩ : Config M) = d := by
        simpa [hs] using h
      rw [← heq]
      by_cases hj : j ∈ M.mask c.state <;> simp [hj]

open Classical in
/-- A successful transition never shortens the output already written. -/
private theorem next_out_length {b ℓ : ℕ} (M : Transducer b ℓ)
    {x : Fin ℓ → ℕ → Fin b} {c d : Config M}
    (h : M.next x c = some d) : c.out.length ≤ d.out.length := by
  unfold Transducer.next at h
  cases hs : M.step c.state (fun i => x i.1 (c.pos i.1)) with
  | none =>
      simp [hs] at h
  | some r =>
      have heq : (⟨r.1,
          fun k => if k ∈ M.mask c.state then c.pos k + 1 else c.pos k,
          c.out ++ r.2⟩ : Config M) = d := by
        simpa [hs] using h
      rw [← heq]
      simp

open Classical in
/-- Input cursors are monotone along every defined finite run. -/
private theorem config_pos_mono_add {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) {t s : ℕ} {c d : Config M}
    (hc : M.config x t = some c) (hd : M.config x (t + s) = some d)
    (j : Fin ℓ) : c.pos j ≤ d.pos j := by
  induction s generalizing c d with
  | zero =>
      have heq : c = d := Option.some.inj (hc.symm.trans (by simpa using hd))
      subst d
      exact le_rfl
  | succ s ih =>
      rw [Nat.add_succ, Transducer.config] at hd
      cases hm : M.config x (t + s) with
      | none =>
          simp [hm] at hd
      | some e =>
          have hstep : M.next x e = some d := by
            simpa [hm] using hd
          exact (ih hc hm).trans (next_pos_bounds M hstep j).1

open Classical in
/-- Input cursors are monotone between any two times in a defined run. -/
private theorem config_pos_mono {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) {t t' : ℕ} {c d : Config M}
    (ht : t ≤ t') (hc : M.config x t = some c) (hd : M.config x t' = some d)
    (j : Fin ℓ) : c.pos j ≤ d.pos j := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht
  have hd' : M.config x (t + s) = some d := by simpa [hs] using hd
  exact config_pos_mono_add M x hc hd' j

open Classical in
/-- Output lengths are monotone along every defined finite run. -/
private theorem config_out_length_mono_add {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) {t s : ℕ} {c d : Config M}
    (hc : M.config x t = some c) (hd : M.config x (t + s) = some d) :
    c.out.length ≤ d.out.length := by
  induction s generalizing c d with
  | zero =>
      have heq : c = d := Option.some.inj (hc.symm.trans (by simpa using hd))
      subst d
      exact le_rfl
  | succ s ih =>
      rw [Nat.add_succ, Transducer.config] at hd
      cases hm : M.config x (t + s) with
      | none =>
          simp [hm] at hd
      | some e =>
          have hstep : M.next x e = some d := by
            simpa [hm] using hd
          exact (ih hc hm).trans (next_out_length M hstep)

open Classical in
/-- Output lengths are monotone between any two times in a defined run. -/
private theorem config_out_length_mono {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) {t t' : ℕ} {c d : Config M}
    (ht : t ≤ t') (hc : M.config x t = some c) (hd : M.config x t' = some d) :
    c.out.length ≤ d.out.length := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht
  have hd' : M.config x (t + s) = some d := by simpa [hs] using hd
  exact config_out_length_mono_add M x hc hd'

open Classical in
/-- A run that has reached cursor n has previously visited every smaller primary cursor. -/
private theorem config_reaches_primary {b : ℕ} (M : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) {t : ℕ} {c : Config M}
    (hc : M.config x t = some c) {n : ℕ} (hn : n ≤ c.pos 0) :
    ∃ s d, s ≤ t ∧ M.config x s = some d ∧ d.pos 0 = n := by
  induction t generalizing c n with
  | zero =>
      have heq : c = M.init :=
        Option.some.inj (by simpa [Transducer.config] using hc.symm)
      subst c
      have hn0 : n = 0 := by simp [Transducer.init] at hn; omega
      exact ⟨0, M.init, by omega, by simp [Transducer.config], by
        simpa [Transducer.init] using hn0.symm⟩
  | succ t ih =>
      cases hp : M.config x t with
      | none =>
          simp [Transducer.config, hp] at hc
      | some e =>
          have hstep : M.next x e = some c := by
            simpa [Transducer.config, hp] using hc
          have hbounds := next_pos_bounds M hstep (0 : Fin 2)
          by_cases hn' : n ≤ e.pos 0
          · obtain ⟨s, d, hs, hd, hpos⟩ := ih hp hn'
            exact ⟨s, d, by omega, hd, hpos⟩
          · have hpos : c.pos 0 = n := by omega
            refine ⟨t + 1, c, le_rfl, ?_, hpos⟩
            simpa [Transducer.config, hp] using hstep

open Classical in
/-- The accepting run's primary cursor eventually exceeds every fixed bound. -/
private theorem eventually_primary_ge {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x) (L : ℕ) :
    ∀ᶠ t in atTop, ∃ c, C.config x t = some c ∧ L ≤ c.pos 0 := by
  obtain ⟨T, c, hc, hL⟩ := hacc.2.1 (0 : Fin 2) L
  filter_upwards [eventually_ge_atTop T] with t ht
  cases hct : C.config x t with
  | none =>
      have hsome := hacc.1 t
      simp [hct] at hsome
  | some d =>
      have hmono : c.pos 0 ≤ d.pos 0 :=
        config_pos_mono C x ht hc hct (0 : Fin 2)
      exact ⟨d, rfl, hL.trans hmono⟩

open Classical in
/-- A strict deficit in the extended-real ratio has a rational-sized reciprocal deficit. -/
private theorem exists_deficit_index {r : ℝ≥0∞} (hr : r < 1) :
    ∃ j : ℕ, 3 ≤ j ∧ r < ENNReal.ofReal (1 - 2 / (j : ℝ)) := by
  have hrR : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have hrRlt : r.toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono ENNReal.coe_ne_top hr
  have hδ : 0 < 1 - r.toReal := sub_pos.mpr hrRlt
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / (1 - r.toReal))
  have hjpos : 0 < (j : ℝ) := (div_pos (by norm_num) hδ).trans hj
  have hmul : (2 : ℝ) < (j : ℝ) * (1 - r.toReal) := by
    calc
      2 = (2 / (1 - r.toReal)) * (1 - r.toReal) := by field_simp
      _ < (j : ℝ) * (1 - r.toReal) :=
        mul_lt_mul_of_pos_right hj hδ
  have hfrac : 2 / (j : ℝ) < 1 - r.toReal := by
    rw [div_lt_iff₀ hjpos]
    nlinarith [hmul]
  have htwole : (2 : ℝ) ≤ 2 / (1 - r.toReal) := by
    rw [le_div_iff₀ hδ]
    nlinarith [hrR]
  have hjreal : (2 : ℝ) < (j : ℝ) := htwole.trans_lt hj
  have hjthree : 3 ≤ j := by exact_mod_cast hjreal
  have hreal : r.toReal < 1 - 2 / (j : ℝ) := by linarith [hfrac]
  have hrfin : r ≠ ∞ := ne_of_lt (lt_of_lt_of_le hr le_top)
  exact ⟨j, hjthree, (ENNReal.lt_ofReal_iff_toReal_lt hrfin).2 hreal⟩

open Classical in
/-- A stream with ratio below one belongs to a fixed-deficit cylinder limsup. -/
private theorem ratio_deficit_limsup {b : ℕ} (C : Transducer b 2)
    (y x : ℕ → Fin b) (M : ℕ)
    (hacc : C.Accepts (input2 x y))
    (hratio : C.ratio Nat.two_pos (input2 x y) < 1) :
    ∃ j : ℕ, 3 ≤ j ∧ x ∈ Filter.limsup (deficitEvents C y j M) atTop := by
  obtain ⟨j, hj, hthreshold⟩ := exists_deficit_index hratio
  let q : ℝ := 1 - 2 / (j : ℝ)
  have hjpos : 0 < j := by omega
  have hjRpos : 0 < (j : ℝ) := by exact_mod_cast hjpos
  have hjRtwo : (2 : ℝ) < (j : ℝ) := by
    exact_mod_cast (show 2 < j by omega)
  have hdiv : 2 / (j : ℝ) < 1 := (div_lt_one hjRpos).2 hjRtwo
  have hqpos : 0 < q := by
    dsimp [q]
    exact sub_pos.mpr hdiv
  have key : ∀ u : ℕ → ℝ≥0∞, liminf u atTop < ENNReal.ofReal (1 - 2 / (j : ℝ)) →
      ∃ᶠ t in atTop, u t < ENNReal.ofReal (1 - 2 / (j : ℝ)) :=
    fun u h => frequently_lt_of_liminf_lt (h := h)
  have hfreq := key _ hthreshold
  have hfreqEvents : ∃ᶠ k in atTop, x ∈ deficitEvents C y j M k := by
    refine Filter.frequently_atTop.2 fun k₀ => ?_
    let L := max (j * (k₀ + M)) (j * j)
    have hevent := eventually_primary_ge C (input2 x y) hacc L
    obtain ⟨t, hgood, c, hc, hlarge⟩ := (hfreq.and_eventually hevent).exists
    have hnn : j * j ≤ c.pos 0 :=
      (le_max_right (j * (k₀ + M)) (j * j)).trans hlarge
    have hnk : j * (k₀ + M) ≤ c.pos 0 :=
      (le_max_left (j * (k₀ + M)) (j * j)).trans hlarge
    let qcur := c.pos 0 / j
    have hqcurJ : j ≤ qcur := by
      change j ≤ c.pos 0 / j
      exact (Nat.le_div_iff_mul_le hjpos).2 hnn
    have hqcurLower : k₀ + M ≤ qcur := by
      change k₀ + M ≤ c.pos 0 / j
      apply (Nat.le_div_iff_mul_le hjpos).2
      simpa [Nat.mul_comm] using hnk
    have hdivmod : c.pos 0 = j * qcur + c.pos 0 % j := by
      change c.pos 0 = j * (c.pos 0 / j) + c.pos 0 % j
      exact (Nat.div_add_mod (c.pos 0) j).symm
    have hrem : c.pos 0 % j < j := Nat.mod_lt _ hjpos
    have hupper : c.pos 0 < j * (qcur + 1) := by
      calc
        c.pos 0 = j * qcur + c.pos 0 % j := hdivmod
        _ < j * qcur + j := Nat.add_lt_add_left hrem _
        _ = j * (qcur + 1) := (Nat.mul_succ j qcur).symm
    have hnpos : 0 < c.pos 0 := (Nat.mul_pos hjpos hjpos).trans_le hnn
    have hratAt : C.ratioAt c Nat.two_pos < ENNReal.ofReal q := by
      have h := hgood
      simp only [hc] at h
      exact h
    have hfinite : C.ratioAt c Nat.two_pos ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hratAt.le
    have hquot : (c.out.length : ℝ) / (c.pos 0 : ℝ) < q := by
      have h := (ENNReal.lt_ofReal_iff_toReal_lt hfinite).1 hratAt
      simpa [Transducer.ratioAt, hnpos.ne', ENNReal.toReal_div] using h
    have hlenR : (c.out.length : ℝ) < q * (c.pos 0 : ℝ) :=
      (div_lt_iff₀ (by exact_mod_cast hnpos)).1 hquot
    have hupperR : (c.pos 0 : ℝ) < (j : ℝ) * ((qcur : ℝ) + 1) := by
      exact_mod_cast hupper
    have hqmul : q * (j : ℝ) = (j : ℝ) - 2 := by
      change (1 - 2 / (j : ℝ)) * (j : ℝ) = (j : ℝ) - 2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hjRpos.ne']
    have hqbound : q * (c.pos 0 : ℝ) < (((j - 1) * qcur : ℕ) : ℝ) := by
      calc
        q * (c.pos 0 : ℝ) <
            q * ((j : ℝ) * ((qcur : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hupperR hqpos
        _ = ((j : ℝ) - 2) * ((qcur : ℝ) + 1) := by
          rw [← mul_assoc, hqmul]
        _ ≤ (((j - 1) * qcur : ℕ) : ℝ) := by
          have hqle : (j : ℝ) ≤ (qcur : ℝ) := Nat.cast_le.mpr hqcurJ
          rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one]
          calc
            _ = ((j : ℝ) - 1) * (qcur : ℝ) +
                ((j : ℝ) - 2 - (qcur : ℝ)) := by ring
            _ ≤ _ := by linarith only [hqle]
    have hlenNat : c.out.length < (j - 1) * qcur := by
      exact_mod_cast (lt_trans hlenR hqbound)
    have hmle : j * qcur ≤ c.pos 0 :=
      (Nat.le_add_right _ _).trans_eq hdivmod.symm
    obtain ⟨s, d, hsT, hsCfg, hsPos⟩ :=
      config_reaches_primary C (input2 x y) hc (n := j * qcur) hmle
    have hlenMono : d.out.length ≤ c.out.length :=
      config_out_length_mono C (input2 x y) hsT hsCfg hc
    have hlenEarlier : d.out.length < (j - 1) * qcur :=
      lt_of_le_of_lt hlenMono hlenNat
    let k := qcur - M
    have hk₀ : k₀ ≤ k := by dsimp [k]; omega
    have hqM : qcur = k + M := by dsimp [k]; omega
    have hsPos' : d.pos 0 = j * (k + M) := by
      simpa [hqM] using hsPos
    have hlenEarlier' : d.out.length < (j - 1) * (k + M) := by
      simpa [hqM] using hlenEarlier
    let u : Fin (j * (k + M)) → Fin b := fun i => x i
    have hu : u ∈ acceptedPrefixes C y (j * (k + M)) ((j - 1) * (k + M)) := by
      change ∃ x₀ : ℕ → Fin b,
        (∀ i : Fin (j * (k + M)), x₀ i = u i) ∧
        C.Accepts (input2 x₀ y) ∧
        ∃ t₀ d₀, C.config (input2 x₀ y) t₀ = some d₀ ∧
          d₀.pos 0 = j * (k + M) ∧ d₀.out.length < (j - 1) * (k + M)
      exact ⟨x, by intro i; rfl, hacc, s, d, hsCfg, hsPos', hlenEarlier'⟩
    have huA : u ∈ prefixFamily C y j M k := by
      simp [prefixFamily, hu]
    have hxE : x ∈ deficitEvents C y j M k := by
      change (fun i : Fin (j * (k + M)) => x i) ∈ prefixFamily C y j M k
      exact huA
    exact ⟨k, hk₀, hxE⟩
  exact ⟨j, hj, (Filter.mem_limsup_iff_frequently_mem).2 hfreqEvents⟩

open Classical in
/-- The linear-geometric majorant is summable after any finite shift. -/
private theorem prefixMajorant_summable {b : ℕ} (C : Transducer b 2)
    (hb : 2 ≤ b) (K j M : ℕ) (_hj : 3 ≤ j) :
    Summable (fun k => prefixMajorant C K j M k) := by
  let r : ℝ := (b : ℝ)⁻¹
  have hbR : (1 : ℝ) < (b : ℝ) := by
    exact_mod_cast (show 1 < b by omega)
  have hbpos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hbR
  have hr0 : 0 ≤ r := inv_nonneg.mpr hbpos.le
  have hr1 : r < 1 := by
    change (b : ℝ)⁻¹ < 1
    rw [← one_div]
    exact (div_lt_one hbpos).2 hbR
  have hrnorm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have hgeom : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one hr0 hr1
  have hlin : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hrnorm
  let f : ℕ → ℝ := fun n =>
    (C.size : ℝ) * (((K : ℝ) * (j : ℝ)) * ((n : ℝ) * r ^ n) + r ^ n)
  have hf : Summable f :=
    ((hlin.mul_left ((K : ℝ) * (j : ℝ))).add hgeom).mul_left (C.size : ℝ)
  have hshift : Summable (fun k : ℕ => f (k + M)) :=
    (summable_nat_add_iff M (f := f)).2 hf
  have he : (fun k : ℕ => prefixMajorant C K j M k) =
      (fun k : ℕ => f (k + M)) := by
    funext k
    dsimp only [prefixMajorant, f, r]
    push_cast
    ring
  rw [he]
  exact hshift

open Classical in
/-- Cancel the contribution of the output-length exponent from a
cylinder weight, leaving the reciprocal power for the deficit. -/
private theorem power_weight_cancel (a r : ℝ) (hr : r ≠ 0) (u v : ℕ) :
    a * r ^ u * (r ^ (u + v))⁻¹ = a * (r⁻¹) ^ v := by
  rw [pow_add, mul_inv_rev, inv_pow]
  calc
    _ = a * (r ^ u * (r ^ u)⁻¹) * (r ^ v)⁻¹ := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hr), mul_one]

open Classical in
/-- The cardinal bound yields a summable upper bound on each cylinder
event, since the difference between the input and output cutoffs is
exactly the shifted index. -/
private theorem prefixFamily_measure_le {b : ℕ} (hb : 2 ≤ b)
    (C : Transducer b 2) (y : ℕ → Fin b) (K M j : ℕ) (hj : 3 ≤ j)
    (hbound : ∀ n N : ℕ, M ≤ n →
      (acceptedPrefixes C y n N).ncard ≤ C.size * (K * n + 1) * b ^ N)
    (k : ℕ) :
    unifMeasure b (by omega) (deficitEvents C y j M k) ≤
      ENNReal.ofReal (prefixMajorant C K j M k) := by
  change unifMeasure b (by omega) (prefixCylinderUnion (prefixFamily C y j M k)) ≤ _
  rw [prefixCylinderUnion_measure (by omega : 0 < b)]
  apply ENNReal.ofReal_le_ofReal
  have hbR : (0 : ℝ) < (b : ℝ) := by
    exact_mod_cast (show 0 < b by omega)
  have hcard : ((prefixFamily C y j M k).card : ℝ) ≤
      ((C.size * (K * (j * (k + M)) + 1) * b ^ ((j - 1) * (k + M)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (prefixFamily_card_bound C y K M j hj hbound k)
  simp only [Nat.cast_mul, Nat.cast_pow] at hcard
  have hsplit : (j - 1) * (k + M) + (k + M) = j * (k + M) := by
    calc
      _ = (j - 1 + 1) * (k + M) := (Nat.succ_mul _ _).symm
      _ = _ := congrArg (fun t : ℕ => t * (k + M)) (by omega)
  calc
    _ ≤ (C.size : ℝ) * ((K * (j * (k + M)) + 1 : ℕ) : ℝ) *
          (b : ℝ) ^ ((j - 1) * (k + M)) * ((b : ℝ) ^ (j * (k + M)))⁻¹ :=
      mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr (pow_nonneg hbR.le _))
    _ = prefixMajorant C K j M k := by
      have H := power_weight_cancel
        ((C.size : ℝ) * ((K * (j * (k + M)) + 1 : ℕ) : ℝ))
        (b : ℝ) hbR.ne' ((j - 1) * (k + M)) (k + M)
      rw [hsplit] at H
      exact H

open Classical in
/-- The geometric record bound makes each fixed-deficit cylinder limsup null. -/
private theorem prefixFamily_limsup_null {b : ℕ} (hb : 2 ≤ b)
    (C : Transducer b 2) (y : ℕ → Fin b) (K M j : ℕ) (hj : 3 ≤ j)
    (hbound : ∀ n N : ℕ, M ≤ n →
      (acceptedPrefixes C y n N).ncard ≤ C.size * (K * n + 1) * b ^ N) :
    unifMeasure b (by omega)
      (Filter.limsup (deficitEvents C y j M) atTop) = 0 := by
  have hmajorant : Summable (fun k => prefixMajorant C K j M k) :=
    prefixMajorant_summable C hb K j M hj
  have htsum :
      (∑' k, unifMeasure b (by omega) (deficitEvents C y j M k)) ≠ ∞ := by
    apply ne_of_lt
    calc
      (∑' k, unifMeasure b (by omega) (deficitEvents C y j M k)) ≤
          ∑' k, ENNReal.ofReal (prefixMajorant C K j M k) :=
        tsum_le_tsum (fun k =>
          prefixFamily_measure_le hb C y K M j hj hbound k)
      _ < ∞ := hmajorant.tsum_ofReal_lt_top
  exact MeasureTheory.measure_limsup_atTop_eq_zero htsum

open Classical in
/-- The exceptional limsup for a fixed reciprocal deficit, with small indices excluded. -/
private noncomputable def deficitLimsup {b : ℕ} (C : Transducer b 2)
    (y : ℕ → Fin b) (M j : ℕ) : Set (ℕ → Fin b) :=
  if 3 ≤ j then Filter.limsup (deficitEvents C y j M) atTop else ∅

open Classical in
/-- Theorem 5.4, fixed compressor, given the prefix bound: compressing below ratio one
happens on a null set of primary streams. -/
theorem null_compressed_set_of_prefix_bound {b : ℕ} (hb : 2 ≤ b) (C : Transducer b 2)
    (y : ℕ → Fin b) (K M : ℕ)
    (hbound : ∀ n N : ℕ, M ≤ n →
      (acceptedPrefixes C y n N).ncard ≤ C.size * (K * n + 1) * b ^ N) :
    unifMeasure b (by omega)
      {x | C.Accepts (input2 x y) ∧ C.ratio Nat.two_pos (input2 x y) < 1} = 0 := by
  have hnull : unifMeasure b (by omega)
      (⋃ j : ℕ, deficitLimsup C y M j) = 0 := by
    refine measure_iUnion_null fun j => ?_
    by_cases hj : 3 ≤ j
    · simpa [deficitLimsup, hj] using
        prefixFamily_limsup_null hb C y K M j hj hbound
    · simp [deficitLimsup, hj]
  have hsubset :
      {x | C.Accepts (input2 x y) ∧ C.ratio Nat.two_pos (input2 x y) < 1} ⊆
        ⋃ j : ℕ, deficitLimsup C y M j := by
    rintro x ⟨hacc, hratio⟩
    obtain ⟨j, hj, hx⟩ := ratio_deficit_limsup C y x M hacc hratio
    exact Set.mem_iUnion.mpr ⟨j, by simpa [deficitLimsup, hj] using hx⟩
  exact measure_mono_null hsubset hnull

end Agafonov.Becher
