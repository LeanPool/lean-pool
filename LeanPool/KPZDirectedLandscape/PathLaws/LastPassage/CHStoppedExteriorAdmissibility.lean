/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHSupportLeastMajorant
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHGuardedSupportStoppingDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStoppedBoundaryData
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStoppedRankOneUnequalPins
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHDerivativeStoppingIdentification

/-! # CH stopped exterior admissibility -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace PathLaws.DL

/-- The strict middle comparison in Corwin–Hammond Definition 5.3 follows
from ordered endpoint vectors, with unequal pins at rank one. -/
theorem ch_stopped_endpoint_middle (n : ℕ) (x y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hone : n = 0 → x 0 ≠ y 0) :
    min (x 0) (y 0) < max (x (Fin.last n)) (y (Fin.last n)) := by
  cases n with
  | zero =>
    have h := hone rfl
    simp only [Fin.last_zero] at ⊢
    exact min_lt_max.mpr h
  | succ n =>
    have h : (0 : Fin (n + 2)) < Fin.last (n + 1) := by simp [Fin.lt_def]
    exact (min_le_left _ _).trans_lt ((hx h).trans_le (le_max_left _ _))


/-- The supporting contacts lie above the outer endpoint lower bound by
`support_lines_and_order`. These are the contact comparisons used in
Corwin–Hammond Lemma 5.5 after the derivative cuts of Definition 5.4. -/
theorem ch_support_contacts_lower_bound {a b K M : ℝ} (hab : a ≤ b)
    (f : C(Set.Icc a b, ℝ)) (hK : 0 < K)
    (ha : -M ≤ f ⟨a, le_rfl, hab⟩)
    (hb : -M ≤ f ⟨b, hab, le_rfl⟩) :
    -M ≤ f (leftSupport hab f K) ∧ -M ≤ f (rightSupport hab f K) := by
  -- Evaluate each supporting line at its corresponding outer endpoint.
  obtain ⟨hl, hr, _⟩ := support_lines_and_order hab f hK
  have hl' := hl ⟨a, le_rfl, hab⟩
  have hr' := hr ⟨b, hab, le_rfl⟩
  have hla := (leftSupport hab f K).property.1
  have hrb := (rightSupport hab f K).property.2
  constructor <;> nlinarith


/-- The supporting lines at the left and right contacts have normalized
slopes `K * d` and `-(K * d)`, respectively. This is the Lean wall
certificate for the least-majorant condition of Corwin–Hammond Definition 5.3. -/
def chStoppedWallSupports (K d : ℝ) (w : C(Set.Icc (0 : ℝ) 1, ℝ)) : Prop :=
  ∀ u : Set.Icc (0 : ℝ) 1,
    w u ≤ w ⟨0, by norm_num⟩ + K * d * u.val ∧
    w u ≤ w ⟨1, by norm_num⟩ + K * d * (1 - u.val)

/-- The two normalized support-line tests form a closed set of durations and
walls by continuity of evaluation. This closes the Lean wall certificate
for Corwin–Hammond Definition 5.3 under limits. -/
theorem ch_stoppedWallSupports_closed (K : ℝ) :
    IsClosed {z : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) | chStoppedWallSupports K z.1 z.2} := by
  -- An arbitrary intersection of closed pointwise inequalities is closed.
  have heq : {z : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) | chStoppedWallSupports K z.1 z.2} =
      ⋂ u : Set.Icc (0 : ℝ) 1,
        ({z | z.2 u ≤ z.2 ⟨0, by norm_num⟩ + K * z.1 * u.val} ∩
         {z | z.2 u ≤ z.2 ⟨1, by norm_num⟩ + K * z.1 * (1 - u.val)}) := by
    ext z
    simp [chStoppedWallSupports]
  rw [heq]
  apply isClosed_iInter
  intro u
  apply IsClosed.inter <;> apply isClosed_le <;> fun_prop

/-- Supporting-line tests on the actual stopped wall are measurable in the
stopped exterior field, using `rescaledMelonStoppingExterior_lowerWall_measurable`
and the stopped-time readouts from Corwin–Hammond §6 (57). -/
theorem ch_stoppedWallSupports_exterior_measurable {N k : ℕ}
    (hk : k < N + 1) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) (K : ℝ) :
    MeasurableSet[rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop]
      {X | chStoppedWallSupports K (right X - left X)
        (rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val)
          ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩)} := by
  let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop
  let : MeasurableSpace (Fin (N + 1) → C(Set.Icc A B, ℝ)) := m
  have hg : ∀ X, A < left X ∧ right X < B := fun X => ⟨(hguard X).1, (hguard X).2.2⟩
  have hl := rescaledMelonStoppingExterior_left_measurable (rescaledMelonTopBlock N k)
    A B left right hg hstop
  have hr := rescaledMelonStoppingExterior_right_measurable (rescaledMelonTopBlock N k)
    A B left right hg hstop
  have hw := rescaledMelonStoppingExterior_lowerWall_measurable hk A B left right hguard hstop
  exact (ch_stoppedWallSupports_closed K).measurableSet.preimage ((hr.sub hl).prodMk hw)


/-- The measurable supporting-line tests give the least concave majorant
certificate on the normalized window, by `ch_support_leastConcaveMajorant`
(Corwin–Hammond Definition 5.3). The normalized slope is `K * d`. -/
theorem ch_stoppedWallSupports_majorant (K : ℝ≥0) (d : ℝ≥0)
    (w : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hs : chStoppedWallSupports K d w) :
    ∃ g : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) g ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, w (Set.projIcc 0 1 (by norm_num) t) ≤ g t) ∧
      (∀ v : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) v →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, w (Set.projIcc 0 1 (by norm_num) t) ≤ v t) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ v t) ∧
      LipschitzWith (K * d) (fun t : Set.Icc (0 : ℝ) 1 => g t) := by
  -- Convert the two normalized inequalities to the accepted support theorem.
  apply ch_support_leastConcaveMajorant (by norm_num)
    (fun t => w (Set.projIcc 0 1 (by norm_num) t)) (K * d)
  · intro t ht
    have h := (hs ⟨t, ht⟩).1
    simpa only [Set.projIcc_of_mem _ ht, Set.projIcc_left, NNReal.coe_mul,
      sub_zero] using h
  · intro t ht
    have h := (hs ⟨t, ht⟩).2
    simpa only [Set.projIcc_of_mem _ ht, Set.projIcc_right, NNReal.coe_mul] using h


/-- The stopped boundary test for the construction of Proposition 3.5 and
Definition 5.3: half-unit insets, support lines, ordered pins, wall clearance,
and the complete endpoint range condition. -/
def chStoppedBoundaryGood (n : ℕ) (T M l r : ℝ)
    (w : C(Set.Icc (0 : ℝ) 1, ℝ)) (x y : Fin (n + 1) → ℝ) : Prop :=
  -(T + 2) ≤ l ∧ l ≤ -(T + 2) + 1 / 2 ∧
  T + 2 - 1 / 2 ≤ r ∧ r ≤ T + 2 ∧
  chStoppedWallSupports (4 * M) (r - l) w ∧
  StrictMono x ∧ StrictMono y ∧
  w ⟨0, by norm_num⟩ < x 0 ∧ w ⟨1, by norm_num⟩ < y 0 ∧
  -M ≤ min (x 0) (y 0) ∧
  min (x 0) (y 0) < max (x (Fin.last n)) (y (Fin.last n)) ∧
  max (x (Fin.last n)) (y (Fin.last n)) ≤ M

/-- The boundary test is measurable whenever its times, normalized wall and
pin vectors are measurable. The support-line condition is closed by
`ch_stoppedWallSupports_closed` (Corwin–Hammond Definition 5.3 and §6 (57)). -/
theorem ch_stoppedBoundaryGood_measurable {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (T M : ℝ) (l r : Ω → ℝ)
    (w : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)) (x y : Ω → Fin (n + 1) → ℝ)
    (hl : Measurable l) (hr : Measurable r) (hw : Measurable w)
    (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {z | chStoppedBoundaryGood n T M (l z) (r z) (w z) (x z) (y z)} := by
  have hmono (v : Ω → Fin (n + 1) → ℝ) (hv : Measurable v) :
      MeasurableSet {z | StrictMono (v z)} := by
    have heq : {z | StrictMono (v z)} = ⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1),
        ⋂ (_ : i < j), {z | v z i < v z j} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter]
      rfl
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt ((measurable_pi_apply i).comp hv)
        ((measurable_pi_apply j).comp hv)
  have hs := (ch_stoppedWallSupports_closed (4 * M)).measurableSet.preimage ((hr.sub hl).prodMk hw)
  have hw0 := (ContinuousMap.measurable_eval ⟨0, by norm_num⟩).comp hw
  have hw1 := (ContinuousMap.measurable_eval ⟨1, by norm_num⟩).comp hw
  have hx0 := (measurable_pi_apply 0).comp hx
  have hy0 := (measurable_pi_apply 0).comp hy
  have hxl := (measurable_pi_apply (Fin.last n)).comp hx
  have hyl := (measurable_pi_apply (Fin.last n)).comp hy
  exact (measurableSet_le measurable_const hl).inter
    ((measurableSet_le hl measurable_const).inter
    ((measurableSet_le measurable_const hr).inter
    ((measurableSet_le hr measurable_const).inter
    (hs.inter ((hmono x hx).inter ((hmono y hy).inter
    ((measurableSet_lt hw0 hx0).inter ((measurableSet_lt hw1 hy0).inter
    ((measurableSet_le measurable_const (hx0.min hy0)).inter
    ((measurableSet_lt (hx0.min hy0) (hxl.max hyl)).inter
      (measurableSet_le (hxl.max hyl) measurable_const)))))))))))


/-- The literal stopped boundary test is measurable in the stopped exterior
field, using `rescaledMelonStoppingExterior_endpointVectors_measurable` and
`rescaledMelonStoppingExterior_lowerWall_measurable` (§6 (57)). -/
theorem ch_stoppedBoundaryGood_exterior_measurable {N n : ℕ}
    (hk : n + 1 < N + 1) (A B T M : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N (n + 1)) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) :
    MeasurableSet[rescaledMelonStoppingExterior (rescaledMelonTopBlock N (n + 1)) A B left right
      hstop]
      {X | chStoppedBoundaryGood n T M (left X) (right X)
        (rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val)
          ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩)
        (fun i => X (rescaledMelonTopRow hk.le i).val
          ⟨left X, (hguard X).1.le, ((hguard X).2.1.trans (hguard X).2.2).le⟩)
        (fun i => X (rescaledMelonTopRow hk.le i).val
          ⟨right X, ((hguard X).1.trans (hguard X).2.1).le, (hguard X).2.2.le⟩)} := by
  let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N (n + 1)) A B left right hstop
  let : MeasurableSpace (Fin (N + 1) → C(Set.Icc A B, ℝ)) := m
  have hg : ∀ X, A < left X ∧ right X < B := fun X => ⟨(hguard X).1, (hguard X).2.2⟩
  have hl := rescaledMelonStoppingExterior_left_measurable (rescaledMelonTopBlock N (n + 1))
    A B left right hg hstop
  have hr := rescaledMelonStoppingExterior_right_measurable (rescaledMelonTopBlock N (n + 1))
    A B left right hg hstop
  have hw := rescaledMelonStoppingExterior_lowerWall_measurable hk A B left right hguard hstop
  have hp := rescaledMelonStoppingExterior_endpointVectors_measurable hk.le A B left right hguard
    hstop
  exact ch_stoppedBoundaryGood_measurable n T M _ _ _ _ _ hl hr hw hp.fst hp.snd


/-- The half-unit inset conditions in `chStoppedBoundaryGood` imply the
separation and shifted-core containment used in Proposition 3.5. -/
theorem ch_stoppedBoundaryGood_geometry {n : ℕ} {T M l r : ℝ}
    (hT : 0 < T) (w : C(Set.Icc (0 : ℝ) 1, ℝ)) (x y : Fin (n + 1) → ℝ)
    (h : chStoppedBoundaryGood n T M l r w x y) :
    3 ≤ r - l ∧ r - l ≤ 2 * (T + 2) ∧
      Set.Icc (-T) T ⊆ Set.Icc (l + 1) (r - 1) := by
  obtain ⟨hl₀, hl₁, hr₀, hr₁, _⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  intro t ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩


/-- The support contacts imply the two normalized wall tests by
`support_lines_and_order`, using the contact and secant comparisons of
Corwin–Hammond Lemma 5.5 following the cuts of Definition 5.4. -/
theorem ch_support_contacts_normalized_tests {a b K : ℝ} (hab : a ≤ b)
    (f : C(Set.Icc a b, ℝ)) (hK : 0 < K)
    (hsep : (leftSupport hab f K : ℝ) ≤ rightSupport hab f K) :
    chStoppedWallSupports K ((rightSupport hab f K : ℝ) - leftSupport hab f K)
      (rescaledMelonAffineReadout f ⟨((leftSupport hab f K : ℝ),
        (rightSupport hab f K : ℝ)), (leftSupport hab f K).property.1,
        hsep, (rightSupport hab f K).property.2⟩) := by
  -- Test each global supporting line at the affine point of the stopped interval.
  obtain ⟨hl, hr, _⟩ := support_lines_and_order hab f hK
  intro u
  let p := (⟨((leftSupport hab f K : ℝ), (rightSupport hab f K : ℝ)),
    (leftSupport hab f K).property.1, hsep, (rightSupport hab f K).property.2⟩ :
      {p : ℝ × ℝ // a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b})
  let v : Set.Icc a b := ⟨p.val.1 + (p.val.2 - p.val.1) * u.val, by
    constructor <;> nlinarith [u.property.1, u.property.2, p.property.1, p.property.2.1,
        p.property.2.2]⟩
  have hleft := hl v
  have hright := hr v
  have hzero : rescaledMelonAffineReadout f p ⟨0, by norm_num⟩ = f (leftSupport hab f K) := by
    apply congrArg f
    apply Subtype.ext
    simp [p]
  have hone : rescaledMelonAffineReadout f p ⟨1, by norm_num⟩ = f (rightSupport hab f K) := by
    apply congrArg f
    apply Subtype.ext
    simp [p]
  change rescaledMelonAffineReadout f p u ≤ _ ∧ rescaledMelonAffineReadout f p u ≤ _
  rw [hzero, hone]
  change f v ≤ _ ∧ f v ≤ _
  dsimp [v, p] at hleft hright
  constructor <;> nlinarith


/-- The normalized support inequalities give the elapsed-time least concave
majorant with the original slope `K`, by `ch_support_leastConcaveMajorant`
(Corwin–Hammond Definition 5.3). -/
theorem ch_stoppedWallSupports_elapsed_majorant (K d : ℝ≥0) (hd : 0 < (d : ℝ))
    (w : C(Set.Icc (0 : ℝ) 1, ℝ)) (hs : chStoppedWallSupports K d w) :
    ∃ g : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 (d : ℝ)) g ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (d : ℝ),
        w (Set.projIcc 0 1 (by norm_num) (t / d)) ≤ g t) ∧
      (∀ v : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 (d : ℝ)) v →
        (∀ t ∈ Set.Icc (0 : ℝ) (d : ℝ),
          w (Set.projIcc 0 1 (by norm_num) (t / d)) ≤ v t) →
        ∀ t ∈ Set.Icc (0 : ℝ) (d : ℝ), g t ≤ v t) ∧
      LipschitzWith K (fun t : Set.Icc (0 : ℝ) (d : ℝ) => g t) := by
  -- Pull back each unit-window support test under elapsed-time scaling.
  let f : ℝ → ℝ := fun t => w (Set.projIcc 0 1 (by norm_num) (t / d))
  have hnorm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (d : ℝ)) :
      t / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hd.le, (div_le_one hd).2 ht.2⟩
  have hzero : f 0 = w ⟨0, by norm_num⟩ := by simp [f]
  have hone : f d = w ⟨1, by norm_num⟩ := by simp [f, ne_of_gt hd]
  apply ch_support_leastConcaveMajorant hd f K
  · intro t ht
    have hh := (hs ⟨t / d, hnorm t ht⟩).1
    have hproj : f t = w ⟨t / d, hnorm t ht⟩ := by
      simp only [f, Set.projIcc_of_mem _ (hnorm t ht)]
    rw [hproj, hzero]
    have heq : (d : ℝ) * (t / d) = t := mul_div_cancel₀ t (ne_of_gt hd)
    rw [mul_assoc, heq] at hh
    simpa only [sub_zero] using hh
  · intro t ht
    have hh := (hs ⟨t / d, hnorm t ht⟩).2
    have hproj : f t = w ⟨t / d, hnorm t ht⟩ := by
      simp only [f, Set.projIcc_of_mem _ (hnorm t ht)]
    rw [hproj, hone]
    have heq : (d : ℝ) * (1 - t / d) = (d : ℝ) - t := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hd)]
    rw [mul_assoc, heq] at hh
    exact hh


/-- On the pointwise form of event (29), the guarded support contacts on
`[-(T+2), T+2]` satisfy the auxiliary stopped boundary test. Ordered rows
give wall clearance and pin order; rank one also needs unequal pins, supplied
almost surely by `ch_rescaledMelon_guarded_rank_one_pins_ne`.
`ch_derivativeThresholds_eq_guardedSupport_event29` identifies these contacts
with the extended-right-slope cuts for a least majorant on the same event. The
paper's endpoint convention remains a pending author decision. As in
DL-PLAN-CH-FIXED-STOPPING-DOMAIN, this larger interval is intended to supply
conditional acceptance for a transfer to the fixed window `[-T,T]`; these
auxiliary inequalities are not the final Proposition 3.5 witness. -/
theorem ch_guarded_stoppedBoundaryGood {N n : ℕ} {T U V M : ℝ}
    (hT : 0 < T) (hM : 0 < M) (hk : n + 1 < N + 1)
    (hU : U < -(T + 2)) (hV : T + 2 < V)
    (X : Fin (N + 1) → C(Icc U V, ℝ))
    (horder : ∀ t, StrictMono (fun i : Fin (N + 1) => X i.rev t))
    (hupper : ∀ t : Icc (-(T + 2)) (T + 2),
      X ⟨0, by omega⟩ ⟨t.val, hU.le.trans t.property.1, t.property.2.trans hV.le⟩ ≤ M)
    (ha : -M ≤ chSupportLowerPath hk hU.le hV.le X ⟨-(T + 2), le_rfl, by linarith⟩)
    (hb : -M ≤ chSupportLowerPath hk hU.le hV.le X ⟨T + 2, by linarith, le_rfl⟩)
    (hone : n = 0 →
      X ⟨0, by omega⟩ ⟨chGuardedSupportLeft hT hk hU.le hV.le M X,
        (chGuardedSupport_guards hT hk hU hV M X).1.1.le,
        ((chGuardedSupport_guards hT hk hU hV M X).1.2.1.trans
          (chGuardedSupport_guards hT hk hU hV M X).1.2.2).le⟩ ≠
      X ⟨0, by omega⟩ ⟨chGuardedSupportRight hT hk hU.le hV.le M X,
        ((chGuardedSupport_guards hT hk hU hV M X).1.1.trans
          (chGuardedSupport_guards hT hk hU hV M X).1.2.1).le,
        (chGuardedSupport_guards hT hk hU hV M X).1.2.2.le⟩) :
    let l := chGuardedSupportLeft hT hk hU.le hV.le M X
    let r := chGuardedSupportRight hT hk hU.le hV.le M X
    let hg := (chGuardedSupport_guards hT hk hU hV M X).1
    let p : {p : ℝ × ℝ // U ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ V} :=
      ⟨(l, r), hg.1.le, hg.2.1.le, hg.2.2.le⟩
    chStoppedBoundaryGood n T M l r
      (rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val) p)
      (fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk.le i).val) p ⟨0, by norm_num⟩)
      (fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk.le i).val) p ⟨1, by norm_num⟩)
        := by
  intro l r hg p
  let f := chSupportLowerPath hk hU.le hV.le X
  let a : ℝ := -(T + 2)
  let b : ℝ := T + 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  -- Global row order bounds the lower wall by the top row on the outer window.
  have hwall : ∀ t : Icc a b, f t ≤ M := by
    intro t
    have ht := horder ⟨t.val, hU.le.trans t.property.1, t.property.2.trans hV.le⟩
    have hi : (⟨n + 1, hk⟩ : Fin (N + 1)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hs : (0 : Fin (N + 1)) < ⟨n + 1, hk⟩ := Fin.pos_iff_ne_zero.mpr hi
    have ho := ht (Fin.rev_lt_rev.mpr hs)
    simp only [Fin.rev_rev] at ho
    exact (le_of_lt ho).trans (hupper t)
  -- Event (29) deactivates the guards and gives both insets.
  have hins := ch_support_windows_separated_for_regularization_at_add_two hT hM f hwall ha hb
  have hcuts := chGuardedSupport_event hT hM hk hU.le hV.le X hwall ha hb
  have hl : l = (leftSupport hab f (4 * M) : ℝ) := hcuts.1
  have hr : r = (rightSupport hab f (4 * M) : ℝ) := hcuts.2.1
  have hsup : chStoppedWallSupports (4 * M) (r - l)
      (rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val) p) := by
    have hs := ch_support_contacts_normalized_tests (K := 4 * M) hab f (by positivity)
      (by rw [← hl, ← hr]; exact hg.2.1.le)
    simp only [← hl, ← hr] at hs
    convert hs using 1
    ext u
    rfl
  -- The selected readouts inherit order and strict clearance from the full melon.
  have hord := rescaledMelonTopBlock_readout_ordered hk.le X horder p
  have hbottom := ch_support_contacts_lower_bound (K := 4 * M) hab f (by positivity) ha hb
  -- Complete endpoint range and the rank-sensitive strict middle comparison.
  dsimp only [chStoppedBoundaryGood]
  refine ⟨by rw [hl]; exact hins.1.1, by rw [hl]; exact hins.1.2,
    by rw [hr]; exact hins.2.1.1, by rw [hr]; exact hins.2.1.2,
    hsup, hord.1 ⟨0, by norm_num⟩, hord.1 ⟨1, by norm_num⟩,
    hord.2 hk 0 ⟨0, by norm_num⟩, hord.2 hk 0 ⟨1, by norm_num⟩, ?_, ?_, ?_⟩
  · have hL : -M ≤ rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val) p ⟨0, by norm_num⟩
    := by
      simpa [rescaledMelonAffineReadout, p, f, chSupportLowerPath, hl] using hbottom.1
    have hR : -M ≤ rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val) p ⟨1, by norm_num⟩
      := by
      simpa [rescaledMelonAffineReadout, p, f, chSupportLowerPath, hr] using hbottom.2
    exact le_min (hL.trans (hord.2 hk 0 ⟨0, by norm_num⟩).le)
      (hR.trans (hord.2 hk 0 ⟨1, by norm_num⟩).le)
  · apply ch_stopped_endpoint_middle n (fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow
    hk.le i).val) p ⟨0, by norm_num⟩) (fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow
    hk.le i).val) p ⟨1, by norm_num⟩) (hord.1 ⟨0, by norm_num⟩)
    intro hn
    subst n
    simpa [rescaledMelonAffineReadout, rescaledMelonTopRow, p] using hone rfl
  · have hL := hupper (leftSupport hab f (4 * M))
    have hR := hupper (rightSupport hab f (4 * M))
    apply max_le
    · simpa [rescaledMelonAffineReadout, rescaledMelonTopRow, p, hl] using hL
    · simpa [rescaledMelonAffineReadout, rescaledMelonTopRow, p, hr] using hR


/-- For the actual normalized melon, event (29) implies the auxiliary boundary
test almost surely at the guarded support contacts on `[-(T+2), T+2]`.
Simultaneous order comes from `rescaledMelonNormalizedWindow_ordered`, and
unequal rank-one pins from `ch_rescaledMelon_guarded_rank_one_pins_ne`.
On this event `ch_derivativeThresholds_eq_guardedSupport_event29` identifies
the contacts with extended-right-slope cuts; the paper's endpoint convention
remains a pending author decision. DL-PLAN-CH-FIXED-STOPPING-DOMAIN uses the
larger interval for conditional acceptance and a transfer to fixed `[-T,T]`;
this auxiliary result is not the final Proposition 3.5 witness. -/
theorem ch_rescaledMelon_event29_stoppedBoundaryGood
    (m n : ℕ) {T U V M : ℝ} (hT : 0 < T) (hM : 0 < M)
    (hk : n + 1 < (m + 1) + 1)
    (hU : U ≤ -(T + 3)) (hV : T + 3 ≤ V)
    (hclock : 0 < rescaledMelonTime ⟨m + 2, by omega⟩ U) :
    let hU' : U < -(T + 2) := by linarith
    let hV' : T + 2 < V := by linarith
    let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow U V)
    ∀ᵐ X ∂P,
      let f := chSupportLowerPath hk hU'.le hV'.le X
      let K : Set (Icc U V) := {t | t.val ∈ Icc (-(T + 2)) (T + 2)}
      (sSup (X ⟨0, by omega⟩ '' K) ≤ M ∧
        -M ≤ f ⟨-(T + 2), le_rfl, by linarith⟩ ∧
        -M ≤ f ⟨T + 2, by linarith, le_rfl⟩) →
      let l := chGuardedSupportLeft hT hk hU'.le hV'.le M X
      let r := chGuardedSupportRight hT hk hU'.le hV'.le M X
      let hg := (chGuardedSupport_guards hT hk hU' hV' M X).1
      let p : {p : ℝ × ℝ // U ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ V} :=
        ⟨(l, r), hg.1.le, hg.2.1.le, hg.2.2.le⟩
      chStoppedBoundaryGood n T M l r
        (rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val) p)
        (fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk.le i).val) p ⟨0,
            by norm_num⟩)
        (fun i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk.le i).val) p ⟨1,
            by norm_num⟩)
          := by
  intro hU' hV' P
  -- Combine simultaneous row order with the actual rank-one inequality.
  have hord := rescaledMelonNormalizedWindow_ordered (B := V) ⟨m + 2, by omega⟩ hclock
  have hone : ∀ᵐ X ∂P, n = 0 →
      X ⟨0, by omega⟩ ⟨chGuardedSupportLeft hT hk hU'.le hV'.le M X,
        (chGuardedSupport_guards hT hk hU' hV' M X).1.1.le,
        ((chGuardedSupport_guards hT hk hU' hV' M X).1.2.1.trans
          (chGuardedSupport_guards hT hk hU' hV' M X).1.2.2).le⟩ ≠
      X ⟨0, by omega⟩ ⟨chGuardedSupportRight hT hk hU'.le hV'.le M X,
        ((chGuardedSupport_guards hT hk hU' hV' M X).1.1.trans
          (chGuardedSupport_guards hT hk hU' hV' M X).1.2.1).le,
        (chGuardedSupport_guards hT hk hU' hV' M X).1.2.2.le⟩ := by
    by_cases hn : n = 0
    · subst n
      have hp := ch_rescaledMelon_guarded_rank_one_pins_ne m hT hU hV hclock M 0 (by norm_num) (by
        norm_num)
      filter_upwards [hp] with X hX _
      simpa only [add_zero, sub_zero] using hX
    · exact Filter.Eventually.of_forall (fun _ h => (hn h).elim)
  filter_upwards [hord, hone] with X hX hne
  intro f K hgood l r hg p
  -- The continuous top-row range bounds the supremum appearing in (29).
  have hupper : ∀ t : Icc (-(T + 2)) (T + 2),
      X ⟨0, by omega⟩ ⟨t.val, hU'.le.trans t.property.1, t.property.2.trans hV'.le⟩ ≤ M := by
    intro t
    apply (le_csSup ?_ ?_).trans hgood.1
    · exact ((isCompact_range (X ⟨0, by omega⟩).continuous).bddAbove).mono
        (by rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩)
    · exact ⟨⟨t.val, hU'.le.trans t.property.1, t.property.2.trans hV'.le⟩, t.property, rfl⟩
  exact ch_guarded_stoppedBoundaryGood hT hM hk hU' hV' X hX hupper hgood.2.1 hgood.2.2 hne

end PathLaws.DL
