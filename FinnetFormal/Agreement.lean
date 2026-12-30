module

public import FinnetFormal.DebtRank

/-!
# The paper, the rule and the engine reach the same damage

`paper` is equation 4 of Bardoscia, Battiston, Caccioli and Caldarelli, *DebtRank: A microscopic foundation for shock
propagation* (2015). `sweep` is the loop of `src/contagion/debtrank.rs` in `finnet-core`, at `dd96fb2`.
-/

@[expose] public section

open Filter Topology Function Set

namespace FinnetFormal

variable {ι : Type*} [Fintype ι] {W : ι → ι → ℝ} {init : ι → ℝ}

open Classical in
/-- Equation 4 of the paper: the damage at the step `n` and at the next one. It starts at 0, and the shock gives
`init`. Each bank passes on its last loss if it was active, that is, with a damage below 1, at the step before. -/
noncomputable def paper (W : ι → ι → ℝ) (init : ι → ℝ) : ℕ → (ι → ℝ) × (ι → ℝ)
  | 0 => (0, init)
  | n + 1 =>
    let (before, now) := paper W init n
    (now, fun i => min 1 (now i + ∑ j, (if before j < 1 then W i j else 0) * (now j - before j)))

/-- Adding the last losses to what was already lost is the same as applying the rule to all that was lost. A bank
that is out has no new loss, and one that reached 1 stays there. -/
theorem paper_step (pos : ∀ i j, 0 ≤ W i j) {a c : ι → ℝ} (ac : a ≤ c) (one : c ≤ 1) (i : ι)
    (last : c i = min 1 (init i + ∑ j, W i j * a j)) :
    min 1 (c i + ∑ j, (if a j < 1 then W i j else 0) * (c j - a j)) = spread W init c i := by
  have active : ∑ j, (if a j < 1 then W i j else 0) * (c j - a j) =
      ∑ j, W i j * c j - ∑ j, W i j * a j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · ring
    · have : c j = a j := le_antisymm ((one j).trans (not_lt.1 h)) (ac j)
      rw [this]; ring
  have more : ∑ j, W i j * a j ≤ ∑ j, W i j * c j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ac j) (pos i j)
  rw [active, last]
  unfold spread
  rcases le_total 1 (init i + ∑ j, W i j * a j) with r | r
  · rw [min_eq_left r, min_eq_left (by linarith), min_eq_left (by linarith)]
  · rw [min_eq_right r]; congr 1; ring

/-- The paper and the rule are the same at every step, and not only at the end. -/
theorem paper_eq (pos : ∀ i j, 0 ≤ W i j) (nonneg : 0 ≤ init) (one : init ≤ 1) (n : ℕ) :
    paper W init (n + 1) = ((spread W init)^[n] init, (spread W init)^[n + 1] init) := by
  have seq : Monotone fun n => (spread W init)^[n] init :=
    (spread_mono pos).monotone_iterate_of_le_map (init_le_spread pos one nonneg)
  have cap : ∀ n, (spread W init)^[n] init ≤ 1 := by
    intro n; cases n with
    | zero => exact one
    | succ n => rw [iterate_succ_apply']; exact fun i => min_le_left _ _
  induction n with
  | zero =>
    refine Prod.ext rfl (funext fun i => ?_)
    exact paper_step (a := 0) pos nonneg one i (by simpa using (one i))
  | succ n ih =>
    have step : paper W init (n + 1 + 1) = ((paper W init (n + 1)).2, fun i => min 1 ((paper W init (n + 1)).2 i +
        ∑ j, (if (paper W init (n + 1)).1 j < 1 then W i j else 0) *
          ((paper W init (n + 1)).2 j - (paper W init (n + 1)).1 j))) := rfl
    rw [step, ih]
    refine Prod.ext rfl (funext fun i => ?_)
    rw [iterate_succ_apply' _ (n + 1)]
    exact paper_step pos (seq (Nat.le_succ n)) (cap _) i
      (by show (spread W init)^[n + 1] init i = _; rw [iterate_succ_apply']; rfl)

/-- One round of the loop of `debtrank`, in `debtrank.rs`: one bank after another, and the ones that come after
already see the new damage. The engine stops when nothing changes by more than `1e-15`, and that is zero here. -/
noncomputable def sweep [DecidableEq ι] (W : ι → ι → ℝ) (init : ι → ℝ) (order : List ι) (h : ι → ℝ) :
    ι → ℝ :=
  order.foldl (fun h i => update h i (spread W init h i)) h

/-- A round of the engine goes up, does not cross the solution `d`, and advances at least as much as the rule. -/
theorem sweep_between [DecidableEq ι] (pos : ∀ i j, 0 ≤ W i j) (order : List ι) {h d : ι → ℝ}
    (up : h ≤ spread W init h) (hd : h ≤ d) (fixed : spread W init d = d) :
    h ≤ sweep W init order h ∧ sweep W init order h ≤ spread W init (sweep W init order h) ∧
      sweep W init order h ≤ d ∧ ∀ i ∈ order, spread W init h i ≤ sweep W init order h i := by
  induction order generalizing h with
  | nil => simp [sweep, up, hd]
  | cons a l ih =>
    set k := update h a (spread W init h a) with hk
    have e : sweep W init (a :: l) h = sweep W init l k := rfl
    have hle : h ≤ k := by
      intro i; by_cases c : i = a
      · subst c; simpa [hk] using up i
      · simp [hk, c]
    have grow := spread_mono (init := init) pos hle
    have kup : k ≤ spread W init k := by
      intro i; by_cases c : i = a
      · subst c; simpa [hk] using grow i
      · simpa [hk, c] using (up i).trans (grow i)
    have kd : k ≤ d := by
      intro i; by_cases c : i = a
      · subst c
        have := spread_mono (init := init) pos hd i
        rw [fixed] at this
        simpa [hk] using this
      · simpa [hk, c] using hd i
    obtain ⟨h1, h2, h3, h4⟩ := ih kup kd
    rw [e]
    refine ⟨hle.trans h1, h2, h3, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · have := h1 i
      simpa [hk] using this
    · exact (grow i).trans (h4 i hi)

/-- **Theorem 5.** The damage of the 2015 paper and the one of the loop of the engine, with the banks in any order,
converge to the least solution of theorem 3. -/
theorem paper_and_engine_agree [DecidableEq ι] (pos : ∀ i j, 0 ≤ W i j) (nonneg : 0 ≤ init) (one : init ≤ 1)
    (order : List ι) (all : ∀ i, i ∈ order) {h : ι → ℝ}
    (hh : IsLeast {h | 0 ≤ h ∧ spread W init h = h} h) :
    Tendsto (fun n => (paper W init n).2) atTop (𝓝 h) ∧
      Tendsto (fun n => (sweep W init order)^[n] init) atTop (𝓝 h) := by
  obtain ⟨d, hd, le, _, lim⟩ := least_damage pos nonneg one
  obtain rfl : d = h := hd.unique hh
  refine ⟨(tendsto_add_atTop_iff_nat 1).1 ?_, ?_⟩
  · simpa only [paper_eq pos nonneg one] using (tendsto_add_atTop_iff_nat 1).2 lim
  · have key : ∀ n, (sweep W init order)^[n] init ≤ spread W init ((sweep W init order)^[n] init) ∧
        (sweep W init order)^[n] init ≤ d ∧ (spread W init)^[n] init ≤ (sweep W init order)^[n] init := by
      intro n
      induction n with
      | zero => exact ⟨init_le_spread pos one nonneg, le, le_rfl⟩
      | succ n ih =>
        obtain ⟨_, h2, h3, h4⟩ := sweep_between pos order ih.1 ih.2.1 hd.1.2
        rw [iterate_succ_apply', iterate_succ_apply']
        exact ⟨h2, h3, fun i => (spread_mono pos ih.2.2 i).trans (h4 i (all i))⟩
    rw [tendsto_pi_nhds] at lim ⊢
    exact fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le (lim i) tendsto_const_nhds
      (fun n => (key n).2.2 i) (fun n => (key n).2.1 i)

end FinnetFormal
