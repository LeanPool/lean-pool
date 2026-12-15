/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Analysis.IntegralCurveAppend

/-! # Gluing regular legs whose support seams are outside the internal faces

Source: manuscript §2.4, lines 269–280. The regular legs can each include a
positive-sector portion between the outer support seam and the internal corner face.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Join three matching original-field paths, retaining the outer support seams.

Source: manuscript §2.4, lines 269–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_TransitionOfInternalLegs. Append the middle path to the incoming path,
then append the outgoing path. The closed-interval gluing theorem supplies the ODE
at both seams. The transition entry is the incoming leg's entry, while its exit
is the sum of the first two durations and the outgoing leg's exit. Split the middle
support interval into the three closed pieces; all belong to the same sector.
Strict partial times give the strict inequalities required by IsTransition.
No equality between these outer seams and the internal faces is asserted. -/
theorem transitionOfInternalLegs {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
    (p : Parameters s) (k : Edge s) (x y a b c entry exit : ℝ)
    (α β χ : ℝ → Plane)
    (hp : p ∈ D.parameters) (hx : 0 < x)
    (hxmem : x ∈ centeredInterval D p (previous k))
    (hymem : y ∈ centeredInterval D p k)
    (hentry : 0 < entry) (hentrya : entry < a) (hb : 0 < b)
    (hexit : 0 < exit) (hexitc : exit < c)
    (hα : IsIntegralCurveOn α (fun _ ↦ parameterField d T p) (Icc 0 a))
    (hβ : IsIntegralCurveOn β (fun _ ↦ parameterField d T p) (Icc 0 b))
    (hχ : IsIntegralCurveOn χ (fun _ ↦ parameterField d T p) (Icc 0 c))
    (hstart : α 0 = centeredParametrization D p (previous k) x)
    (hjoin₁ : α a = β 0) (hjoin₂ : β b = χ 0)
    (hend : χ c = centeredParametrization D p k y)
    (hin : ∀ t ∈ Icc 0 entry, α t ∈ N.incoming k)
    (hαsector : ∀ t ∈ Icc entry a, α t ∈ N.sector p k)
    (hβsector : ∀ t ∈ Icc 0 b, β t ∈ N.sector p k)
    (hχsector : ∀ t ∈ Icc 0 exit, χ t ∈ N.sector p k)
    (hout : ∀ t ∈ Icc exit c, χ t ∈ N.outgoing k) :
    ∃ path, IsTransition D N p k x y (a + b + c) path := by
  have ha : 0 < a := hentry.trans hentrya
  have hc : 0 < c := hexit.trans hexitc
  obtain ⟨γ, hγ, hγα, hγβ⟩ := integralCurve_append (parameterField d T p)
    a b ha.le hb.le α β hα hβ hjoin₁
  have hjoin : γ (a + b) = χ 0 := (hγβ b ⟨hb.le, le_rfl⟩).trans hjoin₂
  obtain ⟨path, hpath, hpathγ, hpathχ⟩ := integralCurve_append (parameterField d T p)
    (a + b) c (by positivity) hc.le γ χ hγ hχ hjoin
  have hleft (t : ℝ) (ht : t ∈ Icc 0 a) : path t = α t :=
    (hpathγ t ⟨ht.1, ht.2.trans (by linarith)⟩).trans (hγα t ht)
  have hmiddle (t : ℝ) (ht : t ∈ Icc a (a + b)) : path t = β (t - a) := by
    have ht' : t - a ∈ Icc 0 b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq := hγβ (t - a) ht'
    rw [add_sub_cancel] at heq
    exact (hpathγ t ⟨by linarith [ht.1], ht.2⟩).trans heq
  have hright (t : ℝ) (ht : t ∈ Icc (a + b) (a + b + c)) :
      path t = χ (t - (a + b)) := by
    have heq := hpathχ (t - (a + b))
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [add_sub_cancel] using heq
  refine ⟨path, hp, hx, hxmem, hymem, by positivity, hpath,
    (hleft 0 ⟨le_rfl, ha.le⟩).trans hstart,
    (hpathχ c ⟨hc.le, le_rfl⟩).trans hend,
    entry, a + b + exit, hentry, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro t ht
    rw [hleft t ⟨ht.1, ht.2.trans hentrya.le⟩]
    exact hin t ht
  · intro t ht
    by_cases hta : t ≤ a
    · rw [hleft t ⟨hentry.le.trans ht.1, hta⟩]
      exact hαsector t ⟨ht.1, hta⟩
    · by_cases htab : t ≤ a + b
      · rw [hmiddle t ⟨(le_of_not_ge hta), htab⟩]
        exact hβsector (t - a) ⟨by linarith, by linarith⟩
      · rw [hright t ⟨le_of_not_ge htab, by linarith [ht.2]⟩]
        exact hχsector (t - (a + b)) ⟨by linarith, by linarith [ht.2]⟩
  · intro t ht
    rw [hright t ⟨by linarith [ht.1], ht.2⟩]
    exact hout (t - (a + b)) ⟨by linarith [ht.1], by linarith [ht.2]⟩

end Hilbert16.HostCyclicPassage
