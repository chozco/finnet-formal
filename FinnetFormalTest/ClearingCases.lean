module

import FinnetFormal.Clearing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Cases solved by hand: the payments

They are the ones of the logbook of FinNetStress, and `finnet-core` has them as tests. Lean checks a proof, and not that the
definition says what it should: this is what these are for.
-/

open Function Set

namespace FinnetFormal

/-- A2: B1 pays 10 of 20 and B2 pays 12 of 15. B3 owes nothing. -/
def a2 : Books (Fin 3) where
  assets := ![85, 100, 100]
  first := ![75, 98, 105]
  shared := ![20, 15, 0]
  owed := !![0, 20, 0; 0, 0, 15; 0, 0, 0]

example : IsGreatest (fixedPoints a2.pay) ![1 / 2, 4 / 5, 1] := by
  constructor
  · refine funext fun i => ?_
    fin_cases i <;> norm_num [a2, Books.pay, Books.payable, Fin.sum_univ_three]
  · intro s e
    have e : a2.pay s = s := e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    norm_num [a2, Books.pay, Books.payable, Fin.sum_univ_three] at e0 e1 e2
    rw [← e0] at e1; norm_num at e1
    intro i; fin_cases i <;> simp [← e0, ← e1, ← e2]

/-- A3: 10 of the 75 that B1 owes outside are not deposits. At par, and before the call. -/
def a3 (first shared : Fin 3 → ℝ) : Books (Fin 3) where
  assets := ![85, 100, 100]
  first := first
  shared := shared
  owed := !![0, 20, 0; 0, 0, 15; 0, 0, 0]

/-- At par, B1 pays 2/3 of 30: 40/3 of the call. Then B2 pays everything. -/
example : IsGreatest (fixedPoints (a3 ![65, 98, 105] ![30, 15, 0]).pay) ![2 / 3, 1, 1] := by
  constructor
  · refine funext fun i => ?_
    fin_cases i <;> norm_num [a3, Books.pay, Books.payable, Fin.sum_univ_three]
  · intro s e
    rw [← (e : (a3 _ _).pay s = s)]
    intro i; fin_cases i
    · norm_num [a3, Books.pay, Books.payable, Fin.sum_univ_three]
    · exact Books.pay_le_one s 1
    · exact Books.pay_le_one s 2

/-- Paid before, B1 pays 1/2 of 20: 10 of the call. Then B2 pays 12 of 15. -/
example : IsGreatest (fixedPoints (a3 ![75, 98, 105] ![20, 15, 0]).pay) ![1 / 2, 4 / 5, 1] := by
  constructor
  · refine funext fun i => ?_
    fin_cases i <;> norm_num [a3, Books.pay, Books.payable, Fin.sum_univ_three]
  · intro s e
    have e : (a3 _ _).pay s = s := e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    norm_num [a3, Books.pay, Books.payable, Fin.sum_univ_three] at e0 e1 e2
    rw [← e0] at e1; norm_num at e1
    intro i; fin_cases i <;> simp [← e0, ← e1, ← e2]

/-- B3: in the ring, paying nothing is a solution too. The greatest is that everybody pays. -/
noncomputable def b3 : Books (Fin 4) where
  assets := fun _ => 30
  first := fun _ => 30
  shared := fun _ => 10
  owed := !![0, 10, 0, 0; 0, 0, 10, 0; 0, 0, 0, 10; 10, 0, 0, 0]

example : (0 : Fin 4 → ℝ) ∈ fixedPoints b3.pay ∧ IsGreatest (fixedPoints b3.pay) 1 := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, fun s e => ?_⟩
  · fin_cases i <;> norm_num [b3, Books.pay, Books.payable, Fin.sum_univ_four]
  · fin_cases i <;> norm_num [b3, Books.pay, Books.payable, Fin.sum_univ_four]
  · rw [← (e : b3.pay s = s)]; exact Books.pay_le_one s

/-- EC-001: whoever has nothing to share out, like the external node, pays everything. -/
example (b : Books (Fin 3)) (s : Fin 3 → ℝ) (h : b.shared 2 = 0) : b.pay s 2 = 1 := by
  simp [Books.pay, h]

end FinnetFormal
