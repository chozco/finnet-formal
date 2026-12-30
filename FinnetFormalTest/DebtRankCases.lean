module

import FinnetFormal.Agreement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Cases solved by hand: DebtRank

They are the ones of the logbook of FinNetStress, and `finnet-core` has them as tests. Lean checks a proof, and not that the
definition says what it should: this is what these are for.
-/

open Function Set

namespace FinnetFormal

/-- A1: the damages are 4/5, 1 and 1. -/
example : IsLeast {h | 0 ≤ h ∧ spread !![0, 0, 0; 20 / 7, 0, 0; 0, 15 / 10, 0] ![4 / 5, 0, 0] h = h}
    ![4 / 5, 1, 1] := by
  constructor
  · refine ⟨fun i => by fin_cases i <;> norm_num, funext fun i => ?_⟩
    fin_cases i <;> norm_num [spread, Fin.sum_univ_three]
  · rintro h ⟨_, e⟩
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    norm_num [spread, Fin.sum_univ_three] at e0 e1 e2
    rw [← e0] at e1; norm_num at e1
    rw [← e1] at e2; norm_num at e2
    intro i; fin_cases i <;> simp [← e0, ← e1, ← e2]

/-- B1: the loss goes around the ring, and the least solution is 32/75, 16/75, 8/75 and 4/75. -/
example : IsLeast {h | 0 ≤ h ∧ spread !![0, 0, 0, 1 / 2; 1 / 2, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 1 / 2, 0]
    ![2 / 5, 0, 0, 0] h = h} ![32 / 75, 16 / 75, 8 / 75, 4 / 75] := by
  constructor
  · refine ⟨fun i => by fin_cases i <;> norm_num, funext fun i => ?_⟩
    fin_cases i <;> norm_num [spread, Fin.sum_univ_four]
  · rintro h ⟨p, e⟩
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    have e3 := congrFun e 3
    simp [spread, Fin.sum_univ_four] at e0 e1 e2 e3
    have p0 := p 0
    have p1 := p 1
    have p2 := p 2
    have p3 := p 3
    simp only [Pi.zero_apply] at p0 p1 p2 p3
    have : 32 / 75 ≤ h 0 ∧ 16 / 75 ≤ h 1 ∧ 8 / 75 ≤ h 2 ∧ 4 / 75 ≤ h 3 := by
      rcases min_choice 1 (2 / 5 + 2⁻¹ * h 3) with a | a <;> rcases min_choice 1 (2⁻¹ * h 0) with b | b <;>
        rcases min_choice 1 (2⁻¹ * h 1) with c | c <;> rcases min_choice 1 (2⁻¹ * h 2) with d | d <;>
        rw [a] at e0 <;> rw [b] at e1 <;> rw [c] at e2 <;> rw [d] at e3 <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    obtain ⟨q0, q1, q2, q3⟩ := this
    intro i; fin_cases i <;> simpa

/-- The exposures of A1 come from what is owed and from the equity: 5, 7 and 10. -/
example : leverage !![0, 20, 0; 0, 0, 15; 0, 0, 0] ![5, 7, 10] = !![0, 0, 0; 20 / 7, 0, 0; 0, 15 / 10, 0] := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [leverage]

/-- The exposures of B1. -/
noncomputable def ring : Fin 4 → Fin 4 → ℝ := !![0, 0, 0, 1 / 2; 1 / 2, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 1 / 2, 0]

/-- The paper in B1: the loss moves one bank per step. -/
example : (paper ring ![2 / 5, 0, 0, 0] 1).2 = ![2 / 5, 1 / 5, 0, 0] ∧
    (paper ring ![2 / 5, 0, 0, 0] 2).2 = ![2 / 5, 1 / 5, 1 / 10, 0] := by
  constructor <;> refine funext fun i => ?_ <;> fin_cases i <;>
    norm_num [paper, ring, Fin.sum_univ_four]

/-- The engine in B1: the loss goes around the whole ring in one round, and comes back in the second. -/
example : sweep ring ![2 / 5, 0, 0, 0] [0, 1, 2, 3] ![2 / 5, 0, 0, 0] = ![2 / 5, 1 / 5, 1 / 10, 1 / 20] ∧
    sweep ring ![2 / 5, 0, 0, 0] [0, 1, 2, 3] ![2 / 5, 1 / 5, 1 / 10, 1 / 20] =
      ![17 / 40, 17 / 80, 17 / 160, 17 / 320] := by
  constructor <;> refine funext fun i => ?_ <;> fin_cases i <;>
    norm_num [sweep, spread, ring, Fin.sum_univ_four, update]

/-- EC-002: a bank without equity keeps its initial damage, whatever it lent. -/
example (owed : Fin 3 → Fin 3 → ℝ) (equity init h : Fin 3 → ℝ) (none : equity 1 ≤ 0) (one : init 1 ≤ 1) :
    spread (leverage owed equity) init h 1 = init 1 := by
  simp [spread, leverage, none.not_gt, one]

/-- EC-003: two banks lent each other three times their equity. A loss of a thousandth in one takes everything from both. -/
example : IsLeast {h | 0 ≤ h ∧ spread !![0, 3; 3, 0] ![1 / 1000, 0] h = h} ![1, 1] := by
  constructor
  · refine ⟨fun i => by fin_cases i <;> norm_num, funext fun i => ?_⟩
    fin_cases i <;> norm_num [spread, Fin.sum_univ_two]
  · rintro h ⟨p, e⟩
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp [spread, Fin.sum_univ_two] at e0 e1
    have p0 := p 0
    have p1 := p 1
    simp only [Pi.zero_apply] at p0 p1
    have : 1 ≤ h 0 ∧ 1 ≤ h 1 := by
      rcases min_choice 1 (1000⁻¹ + 3 * h 1) with a | a <;> rcases min_choice 1 (3 * h 0) with b | b <;>
        rw [a] at e0 <;> rw [b] at e1 <;> refine ⟨?_, ?_⟩ <;>
        linarith [min_le_left 1 (1000⁻¹ + 3 * h 1), min_le_left 1 (3 * h 0)]
    obtain ⟨q0, q1⟩ := this
    intro i; fin_cases i <;> simpa

end FinnetFormal
