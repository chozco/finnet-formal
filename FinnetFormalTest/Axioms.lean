import FinnetFormal

/-!
# Nothing is taken for granted

Each theorem may rest only on the three axioms on which Mathlib rests. A gap shows up here as `sorryAx`, and the test fails.
-/

/-- info: 'FinnetFormal.Books.greatest_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FinnetFormal.Books.greatest_payment

/-- info: 'FinnetFormal.Books.less_assets_pay_less' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FinnetFormal.Books.less_assets_pay_less

/-- info: 'FinnetFormal.least_damage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FinnetFormal.least_damage

/-- info: 'FinnetFormal.larger_shock_more_damage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FinnetFormal.larger_shock_more_damage

/-- info: 'FinnetFormal.paper_and_engine_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FinnetFormal.paper_and_engine_agree
