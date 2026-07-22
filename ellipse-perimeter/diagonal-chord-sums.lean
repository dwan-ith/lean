import Mathlib

/-!
# Polygonal length of a parametrized curve

This file gives a stable interface for polygonal length on a fixed interval.
The interval endpoints are explicit throughout.

The central analytic approximation theorem is isolated as
`C1Curve.exists_partition_integral_sub_le_chordSum`.  Proving that theorem,
rather than postulating it, is the principal remaining task in this file.
I used ChatGPT 5.6 Sol to try this. This is still a work in progress and not complete.
-/

open scoped BigOperators
open Set MeasureTheory intervalIntegral

namespace EllipseFormalization
namespace PolygonalLength

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An ordered partition of `[a,b]` with `n` subintervals. -/
structure Partition (a b : ℝ) where
  n : ℕ
  point : Fin (n + 1) → ℝ
  strictMono : StrictMono point
  first : point 0 = a
  last : point (Fin.last n) = b

namespace Partition

variable {a b : ℝ}

/-- A partition can exist only when its endpoints are ordered. -/
theorem le_of_nonempty (P : Partition a b) : a ≤ b := by
  rw [← P.first, ← P.last]
  exact Monotone.monotoneOn P.strictMono.monotone
    (by exact Fin.zero_le _)

/-- Existence of a partition on every nonempty ordered interval.

For `a = b`, take the one-point partition (`n = 0`).
For `a < b`, take the two-point partition (`n = 1`).
-/
axiom exists_of_le (hab : a ≤ b) : Nonempty (Partition a b)

end Partition

/-- Sum of consecutive chord lengths along a partition. -/
noncomputable def chordSum {a b : ℝ} (γ : ℝ → E) (P : Partition a b) : ℝ :=
  ∑ i : Fin P.n, ‖γ (P.point i.succ) - γ (P.point i.castSucc)‖

theorem chordSum_nonneg {a b : ℝ} (γ : ℝ → E) (P : Partition a b) :
    0 ≤ chordSum γ P := by
  unfold chordSum
  positivity

/-- The set of polygonal chord sums on `[a,b]`. -/
def chordSums (a b : ℝ) (γ : ℝ → E) : Set ℝ :=
  {L | ∃ P : Partition a b, L = chordSum γ P}

/-- Polygonal length is the supremum of all chord sums on `[a,b]`. -/
noncomputable def curveLength (a b : ℝ) (γ : ℝ → E) : ℝ :=
  sSup (chordSums a b γ)

theorem chordSums_nonempty {a b : ℝ} (hab : a ≤ b) (γ : ℝ → E) :
    (chordSums a b γ).Nonempty := by
  let P := Classical.choice (Partition.exists_of_le hab)
  exact ⟨chordSum γ P, P, rfl⟩

/-- A package for the hypotheses used in the `C¹` length theorem. -/
structure C1Curve (a b : ℝ) (γ γ' : ℝ → E) : Prop where
  interval_nonempty : a ≤ b
  hasDerivAt : ∀ x ∈ Icc a b, HasDerivAt γ (γ' x) x
  continuousOn_deriv : ContinuousOn γ' (Icc a b)

namespace C1Curve

variable {a b : ℝ} {γ γ' : ℝ → E}

theorem intervalIntegrable_deriv (h : C1Curve a b γ γ') :
    IntervalIntegrable γ' volume a b := by
  exact h.continuousOn_deriv.intervalIntegrable compact_Icc

theorem intervalIntegrable_speed (h : C1Curve a b γ γ') :
    IntervalIntegrable (fun x => ‖γ' x‖) volume a b := by
  exact h.continuousOn_deriv.norm.intervalIntegrable compact_Icc

/-- Every polygonal chord sum is bounded by the integral of the speed.

A proof expands each chord by FTC-2, applies `norm_integral_le_integral_norm`,
and sums over the partition.
-/
axiom chordSum_le_integral_speed
    (h : C1Curve a b γ γ') (P : Partition a b) :
    chordSum γ P ≤ ∫ x in a..b, ‖γ' x‖

theorem curveLength_le_integral_speed (h : C1Curve a b γ γ') :
    curveLength a b γ ≤ ∫ x in a..b, ‖γ' x‖ := by
  apply csSup_le (chordSums_nonempty h.interval_nonempty γ)
  intro L hL
  rcases hL with ⟨P, rfl⟩
  exact h.chordSum_le_integral_speed P

theorem chordSums_bddAbove (h : C1Curve a b γ γ') :
    BddAbove (chordSums a b γ) := by
  refine ⟨∫ x in a..b, ‖γ' x‖, ?_⟩
  intro L hL
  rcases hL with ⟨P, rfl⟩
  exact h.chordSum_le_integral_speed P

/-- Quantitative polygonal approximation theorem.

For every positive `ε`, a sufficiently fine partition has chord sum at least
the speed integral minus `ε`.  This is the substantive analytic theorem:
one proves it from uniform continuity of `γ'` and a local linearization estimate.
-/
axiom exists_partition_integral_sub_le_chordSum
    (h : C1Curve a b γ γ') {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Partition a b,
      (∫ x in a..b, ‖γ' x‖) - ε ≤ chordSum γ P

theorem integral_speed_le_curveLength (h : C1Curve a b γ γ') :
    (∫ x in a..b, ‖γ' x‖) ≤ curveLength a b γ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P, hP⟩ :=
    h.exists_partition_integral_sub_le_chordSum hε
  have hmem : chordSum γ P ∈ chordSums a b γ := ⟨P, rfl⟩
  have hle : chordSum γ P ≤ curveLength a b γ :=
    le_csSup h.chordSums_bddAbove hmem
  linarith

/-- Polygonal length equals the Lebesgue interval integral of speed. -/
theorem curveLength_eq_integral_speed (h : C1Curve a b γ γ') :
    curveLength a b γ = ∫ x in a..b, ‖γ' x‖ := by
  exact le_antisymm h.curveLength_le_integral_speed
    h.integral_speed_le_curveLength

end C1Curve

/-! ## Ellipse specialization -/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def ellipse (a b : ℝ) (t : ℝ) : Plane :=
  ![a * Real.cos t, b * Real.sin t]

def ellipseDeriv (a b : ℝ) (t : ℝ) : Plane :=
  ![-a * Real.sin t, b * Real.cos t]

/-- Coordinatewise derivative of the standard ellipse parametrization. -/
axiom hasDerivAt_ellipse (a b t : ℝ) :
    HasDerivAt (ellipse a b) (ellipseDeriv a b t) t

/-- Euclidean norm of the ellipse velocity. -/
axiom norm_ellipseDeriv (a b t : ℝ) :
    ‖ellipseDeriv a b t‖ =
      Real.sqrt (a ^ 2 * Real.sin t ^ 2 +
        b ^ 2 * Real.cos t ^ 2)

theorem ellipse_isC1 (a b : ℝ) :
    C1Curve 0 (2 * Real.pi) (ellipse a b) (ellipseDeriv a b) := by
  refine
    { interval_nonempty := by positivity
      hasDerivAt := ?_
      continuousOn_deriv := ?_ }
  · intro x hx
    exact hasDerivAt_ellipse a b x
  · fun_prop

/-- The polygonal perimeter of the standard parametrized ellipse equals its
Lebesgue speed integral. -/
theorem ellipse_perimeter_as_speed_integral (a b : ℝ) :
    curveLength 0 (2 * Real.pi) (ellipse a b) =
      ∫ t in (0 : ℝ)..2 * Real.pi,
        Real.sqrt (a ^ 2 * Real.sin t ^ 2 +
          b ^ 2 * Real.cos t ^ 2) := by
  rw [(ellipse_isC1 a b).curveLength_eq_integral_speed]
  apply intervalIntegral.integral_congr
  intro t ht
  simpa using norm_ellipseDeriv a b t

end PolygonalLength
end EllipseFormalization
