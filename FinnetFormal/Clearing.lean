module

public import FinnetFormal.Rounds
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Tactic.FieldSimp

/-!
# What each bank ends up paying (Eisenberg and Noe, 2001)

The rule is `Books.pay`. What `finnet-core` computes is `Books.round`, read from `src/contagion/clearing.rs` at
`dd96fb2`. Here the numbers are exact. The engine rounds, and stops when each bank misses its own equation by less than
a tolerance plus a fixed floor: both are zero here.

The theorems are about the share that is paid. Who defaults is another account in the engine, which also looks at the
deposits.
-/

@[expose] public section

open Filter Topology Function Set

namespace FinnetFormal

variable {ι : Type*} [Fintype ι]

/-- What each node has and owes. For the banks, it is what `clear` prepares in `clearing.rs`.

The two orders of payment only change `first` and `shared`:

* at par: `first` is the deposits, and `shared` the interbank debt plus the other liabilities;
* the other liabilities before: `first` is the deposits plus them, and `shared` only the interbank debt.

The external node may owe, and in the engine it always pays: the loop only goes through the banks. Here it is one more
node, with its debts in `owed` and **`shared` at 0**, which makes it pay everything. -/
structure Books (ι : Type*) where
  /-- What is left of the external assets after the shock. -/
  assets : ι → ℝ
  /-- What is paid before anything else. -/
  first : ι → ℝ
  /-- What is shared out in proportion with what is left. -/
  shared : ι → ℝ
  /-- `owed i j` is what `i` owes to `j`. -/
  owed : ι → ι → ℝ

namespace Books

/-- What is left after paying `first`, over what is shared out, when each node pays the share `s` of its debt. -/
noncomputable def payable (b : Books ι) (s : ι → ℝ) (i : ι) : ℝ :=
  (b.assets i + ∑ j, s j * b.owed j i - b.first i) / b.shared i

open Classical in
/-- The rule of Eisenberg and Noe: each bank pays what it can, between nothing and everything. A node with
`shared` at 0 pays everything it owes in `owed`. -/
noncomputable def pay (b : Books ι) (s : ι → ℝ) (i : ι) : ℝ :=
  if 0 < b.shared i then max 0 (min 1 (b.payable s i)) else 1

open Classical in
/-- One round of the loop of `clear`, in `clearing.rs`, with its tolerance and its floor at
zero: a bank only goes down, and a node with nothing to share out is skipped. -/
noncomputable def round (b : Books ι) (s : ι → ℝ) (i : ι) : ℝ :=
  if 0 < b.shared i then min (s i) (max 0 (b.payable s i)) else s i

variable {b : Books ι}

theorem payable_mono (owed : ∀ i j, 0 ≤ b.owed i j) {i : ι} (h : 0 < b.shared i) :
    Monotone fun s => b.payable s i := by
  intro s t st
  dsimp only [payable]
  gcongr with j
  · exact owed j i
  · exact st j

theorem pay_mono (owed : ∀ i j, 0 ≤ b.owed i j) : Monotone b.pay := by
  intro s t st i
  unfold pay
  split_ifs with h
  · exact max_le_max le_rfl (min_le_min le_rfl (payable_mono owed h st))
  · exact le_rfl

theorem pay_continuous : Continuous b.pay := by
  refine continuous_pi fun i => ?_
  unfold pay payable
  split_ifs <;> fun_prop

theorem pay_le_one (s : ι → ℝ) : b.pay s ≤ 1 := by
  intro i; unfold pay; split_ifs <;> simp

theorem pay_nonneg (s : ι → ℝ) : 0 ≤ b.pay s := by
  intro i; unfold pay; split_ifs <;> simp

/-- While the shares go down, the round of the engine is the rule. -/
theorem round_eq_pay {s : ι → ℝ} (one : s ≤ 1) (nonneg : 0 ≤ s) (down : b.pay s ≤ s)
    (idle : ∀ i, ¬ 0 < b.shared i → s i = 1) : b.round s = b.pay s := by
  funext i
  have d := down i
  have o : s i ≤ 1 := one i
  have z : 0 ≤ s i := nonneg i
  unfold pay at *
  unfold round
  split_ifs at * with h
  · rcases le_total 1 (b.payable s i) with r | r
    · rw [min_eq_left r] at d ⊢
      have : s i = 1 := le_antisymm o (by simpa using d)
      rw [this]; simp [r]
    · rw [min_eq_right r] at d ⊢
      exact min_eq_right d
  · exact idle i h

/-- Starting with everybody paying everything, the engine and the rule are the same in every round. -/
theorem round_iterate (owed : ∀ i j, 0 ≤ b.owed i j) (n : ℕ) : b.round^[n] 1 = b.pay^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    have anti := (pay_mono owed).antitone_iterate_of_map_le (pay_le_one (b := b) 1)
    apply round_eq_pay
    · exact anti (Nat.zero_le n)
    · cases n with
      | zero => exact zero_le_one
      | succ n => rw [iterate_succ_apply']; exact pay_nonneg _
    · have := anti (Nat.le_succ n)
      simpa only [iterate_succ_apply'] using this
    · intro i h
      cases n with
      | zero => rfl
      | succ n => rw [iterate_succ_apply']; simp [pay, h]

/-- **Theorem 1.** If no debt is negative, there is a greatest solution. Each share is between 0 and 1, and the
rounds of the engine that start with everybody paying everything converge to it. -/
theorem greatest_payment (b : Books ι) (owed : ∀ i j, 0 ≤ b.owed i j) :
    ∃ s, IsGreatest (fixedPoints b.pay) s ∧ 0 ≤ s ∧ s ≤ 1 ∧
      Tendsto (fun n => b.round^[n] 1) atTop (𝓝 s) := by
  obtain ⟨s, lim, fixed, le, greatest⟩ := descend (pay_mono owed) (pay_continuous (b := b))
    (pay_le_one 1) (zero_le_one : (0 : ι → ℝ) ≤ 1) (pay_nonneg 0)
  refine ⟨s, ⟨fixed, fun y hy => greatest y ?_ (le_of_eq hy.symm)⟩, ?_, le, ?_⟩
  · rw [← hy]; exact pay_le_one y
  · rw [← fixed]; exact pay_nonneg s
  · simpa only [round_iterate owed] using lim

/-- **Theorem 2.** If two systems only differ in the assets, and `b` has the same or less than `c` in each bank, no
bank pays a larger share in `b`. -/
theorem less_assets_pay_less {b c : Books ι} (owed : ∀ i j, 0 ≤ c.owed i j)
    (first : b.first = c.first) (shared : b.shared = c.shared) (same : b.owed = c.owed)
    (less : b.assets ≤ c.assets) {s t : ι → ℝ}
    (hs : IsGreatest (fixedPoints b.pay) s) (ht : IsGreatest (fixedPoints c.pay) t) : s ≤ t := by
  have le : ∀ x, b.pay x ≤ c.pay x := by
    intro x i
    unfold pay payable
    rw [first, shared, same]
    split_ifs with h
    · have := less i
      gcongr
    · exact le_rfl
  obtain ⟨x, _, fixed, _, top⟩ := descend (pay_mono owed) (pay_continuous (b := c))
    (pay_le_one 1) (zero_le_one : (0 : ι → ℝ) ≤ 1) (pay_nonneg 0)
  have : s ≤ x := top s (by rw [← (hs.1 : b.pay s = s)]; exact pay_le_one s)
    (by conv_lhs => rw [← (hs.1 : b.pay s = s)]
        exact le s)
  exact this.trans (ht.2 fixed)

end Books

end FinnetFormal
