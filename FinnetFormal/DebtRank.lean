module

public import FinnetFormal.Rounds
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Algebra.Monoid

/-!
# How much equity the network destroys (DebtRank)

The rule is `spread`, with the exposures `leverage`, read from `src/contagion/debtrank.rs` of `finnet-core` at
`dd96fb2`. The nodes are only the banks: the external one has no equity and passes nothing on. That the 2015 paper and
the loop of the engine reach the same solution is in `FinnetFormal.Agreement`.
-/

@[expose] public section

open Filter Topology Function Set

namespace FinnetFormal

variable {ι : Type*}

/-- What `i` lent to `j` over the equity of `i`. `owed j i` is what `j` owes to `i`. A bank without equity has a
row of zeros, so it keeps its initial damage: `debtrank.rs` skips it. In the engine that damage is 0. -/
noncomputable def leverage (owed : ι → ι → ℝ) (equity : ι → ℝ) (i j : ι) : ℝ :=
  if 0 < equity i then owed j i / equity i else 0

theorem leverage_nonneg {owed : ι → ι → ℝ} (pos : ∀ i j, 0 ≤ owed i j) (equity : ι → ℝ) (i j : ι) :
    0 ≤ leverage owed equity i j := by
  unfold leverage; split_ifs with h
  · exact div_nonneg (pos j i) h.le
  · exact le_rfl

variable [Fintype ι] {W : ι → ι → ℝ} {init : ι → ℝ}

/-- The rule: the damage of each bank is the one of its own loss, `init`, plus what it lent to each debtor times
the damage of that debtor. It never goes over 1, which is all of its equity. -/
noncomputable def spread (W : ι → ι → ℝ) (init h : ι → ℝ) (i : ι) : ℝ :=
  min 1 (init i + ∑ j, W i j * h j)

theorem spread_mono (pos : ∀ i j, 0 ≤ W i j) : Monotone (spread W init) := by
  intro h k hk i
  unfold spread
  gcongr with j
  · exact pos i j
  · exact hk j

theorem spread_continuous : Continuous (spread W init) := by
  refine continuous_pi fun i => ?_
  unfold spread
  fun_prop

/-- The first step goes up. -/
theorem init_le_spread (pos : ∀ i j, 0 ≤ W i j) (one : init ≤ 1) {h : ι → ℝ} (nonneg : 0 ≤ h) :
    init ≤ spread W init h := fun i =>
  le_min (one i) (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (pos i j) (nonneg j)))

/-- **Theorem 3.** If no exposure is negative and the initial damage is between 0 and 1, there is a least solution
among those that are not negative. It is between the initial damage and 1, and the rounds of the rule converge to
it. -/
theorem least_damage (pos : ∀ i j, 0 ≤ W i j) (nonneg : 0 ≤ init) (one : init ≤ 1) :
    ∃ h, IsLeast {h | 0 ≤ h ∧ spread W init h = h} h ∧ init ≤ h ∧ h ≤ 1 ∧
      Tendsto (fun n => (spread W init)^[n] init) atTop (𝓝 h) := by
  have cap : ∀ h, spread W init h ≤ 1 := fun h i => min_le_left _ _
  obtain ⟨h, lim, fixed, le, least⟩ := climb (spread_mono pos) spread_continuous
    (init_le_spread pos one nonneg) one (cap 1)
  refine ⟨h, ⟨⟨nonneg.trans le, fixed⟩, fun k hk => least k ?_ hk.2.le⟩, le, least 1 one (cap 1), lim⟩
  rw [← hk.2]; exact init_le_spread pos one hk.1

/-- **Theorem 4.** If one initial damage is the same or larger than another in each bank, no bank ends with less
damage. -/
theorem larger_shock_more_damage (pos : ∀ i j, 0 ≤ W i j) {small large : ι → ℝ}
    (nonneg : 0 ≤ small) (le : small ≤ large) (one : large ≤ 1) {h k : ι → ℝ}
    (hh : IsLeast {h | 0 ≤ h ∧ spread W small h = h} h)
    (hk : IsLeast {h | 0 ≤ h ∧ spread W large h = h} k) : h ≤ k := by
  obtain ⟨x, _, fixed, up, least⟩ := climb (spread_mono pos) (spread_continuous (W := W) (init := small))
    (init_le_spread pos (le.trans one) nonneg) (le.trans one) (fun i => min_le_left _ _)
  have low : x ≤ k := by
    apply least
    · refine le.trans ?_
      conv_rhs => rw [← hk.1.2]
      exact init_le_spread pos one hk.1.1
    · conv_rhs => rw [← hk.1.2]
      intro i; unfold spread; gcongr; exact le i
  exact (hh.2 ⟨nonneg.trans up, fixed⟩).trans low

end FinnetFormal
