module

public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Pi

/-!
# Rounds that only go up, or only go down

Both rules of contagion are solved by repeating a round until nothing moves. The two lemmas here say when that arrives
somewhere, and where. The five theorems come from them.
-/

@[expose] public section

open Filter Topology Function Set

namespace FinnetFormal

variable {ι : Type*}

/-- If a round is monotone and continuous, its first step goes up, and there is a roof that it does not cross, then
the rounds converge to a fixed point. It is the least among everything above the start that the round does not
raise. -/
theorem climb {f : (ι → ℝ) → ι → ℝ} (mono : Monotone f) (cont : Continuous f)
    {start roof : ι → ℝ} (up : start ≤ f start) (below : start ≤ roof) (cap : f roof ≤ roof) :
    ∃ x, Tendsto (fun n => f^[n] start) atTop (𝓝 x) ∧ f x = x ∧ start ≤ x ∧
      ∀ y, start ≤ y → f y ≤ y → x ≤ y := by
  have seq : Monotone (fun n => f^[n] start) := mono.monotone_iterate_of_le_map up
  have under : ∀ y, start ≤ y → f y ≤ y → ∀ n, f^[n] start ≤ y := by
    intro y h1 h2 n
    induction n with
    | zero => exact h1
    | succ n ih => rw [iterate_succ_apply']; exact (mono ih).trans h2
  have bdd : ∀ i, BddAbove (range fun n => f^[n] start i) := fun i =>
    ⟨roof i, by rintro _ ⟨n, rfl⟩; exact under roof below cap n i⟩
  have lim : Tendsto (fun n => f^[n] start) atTop (𝓝 fun i => ⨆ n, f^[n] start i) :=
    tendsto_pi_nhds.2 fun i => tendsto_atTop_ciSup (fun a b h => seq h i) (bdd i)
  exact ⟨_, lim, isFixedPt_of_tendsto_iterate lim cont.continuousAt,
    fun i => le_ciSup (bdd i) 0, fun y h1 h2 => le_of_tendsto' lim (under y h1 h2)⟩

/-- The same upside down: rounds that go down converge to the greatest fixed point below the start. -/
theorem descend {f : (ι → ℝ) → ι → ℝ} (mono : Monotone f) (cont : Continuous f)
    {start floor : ι → ℝ} (down : f start ≤ start) (above : floor ≤ start) (cap : floor ≤ f floor) :
    ∃ x, Tendsto (fun n => f^[n] start) atTop (𝓝 x) ∧ f x = x ∧ x ≤ start ∧
      ∀ y, y ≤ start → y ≤ f y → y ≤ x := by
  have it : ∀ n, (fun x => -f (-x))^[n] (-start) = -(f^[n] start) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; simp
  obtain ⟨x, lim, fixed, le, least⟩ := climb (f := fun x => -f (-x)) (start := -start) (roof := -floor)
    (fun a b h => neg_le_neg (mono (neg_le_neg h))) (by fun_prop) (by simpa using down)
    (by simpa using above) (by simpa using cap)
  refine ⟨-x, ?_, by simpa [neg_eq_iff_eq_neg] using fixed, by simpa using neg_le_neg le, ?_⟩
  · have := lim.neg
    simpa [it] using this
  · intro y h1 h2
    have := least (-y) (neg_le_neg h1) (by simpa using h2)
    simpa using neg_le_neg this

end FinnetFormal
