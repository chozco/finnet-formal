# `finnet-formal`

Lean 4 proofs about the two rules that [`finnet-core`](https://github.com/chozco/finnet-core) uses for contagion between banks: how much of its debt each one pays (Eisenberg and Noe, 2001) and how much equity the network destroys (DebtRank, as of Bardoscia et al., 2015).

## What it does not say

- **It does not prove that the Rust code is right.** The theorems are about exact real numbers. The code rounds and stops at a tolerance, and its own tests cover it.
- **It says nothing about liquidity**: withdrawals of deposits, cuts of interbank funding and forced sales. Withdrawals and cuts change the debts, and not only the assets, so theorems 2 and 4 do not cover them. With liquidity, a larger shock sometimes gives a smaller loss.
- **It does not say who defaults.** `finnet-core` decides it with another account, which also looks at the deposits.
- **It does not say how many rounds are needed**, nor that what the rules suppose about a bank that defaults is what would happen.

## What it proves

| | In words | Statement |
|---|---|---|
| 1 | The payments have a greatest solution. The rounds of `finnet-core`, which start with everybody paying everything, converge to it. | [`Books.greatest_payment`](FinnetFormal/Clearing.lean#L131) |
| 2 | With fewer assets, no bank pays a larger share. | [`Books.less_assets_pay_less`](FinnetFormal/Clearing.lean#L143) |
| 3 | Among the solutions of DebtRank that are not negative, there is a least one. It is between the initial damage and 1. | [`least_damage`](FinnetFormal/DebtRank.lean#L61) |
| 4 | A larger initial damage never leaves a bank with less damage. | [`larger_shock_more_damage`](FinnetFormal/DebtRank.lean#L72) |
| 5 | Equation 4 of the 2015 paper and the loop of `finnet-core`, with the banks in any order, converge to that same solution. | [`paper_and_engine_agree`](FinnetFormal/Agreement.lean#L115) |

They suppose that no debt is negative and that the initial damage is between 0 and 1. The first one covers the two orders of payment of `finnet-core`: other liabilities at par with the interbank debt, or before it.

**The engine is not what the formulas say, step by step.** In the payments, a bank only goes down. In DebtRank, the banks that come after already see the new damage. Both ways are written here as in the code, read from `src/contagion/` at [`dd96fb2`](https://github.com/chozco/finnet-core/tree/dd96fb2/src/contagion), with its tolerance and its rounding limits at zero.

## Why believe it

- **There are no gaps.** The tests, which run on every pull request, check that the five theorems rest only on the three standard axioms of Lean: `propext`, `Classical.choice` and `Quot.sound`.
- **The definitions are tested.** Lean checks a proof, and not that a definition says what it should. Seven systems solved by hand, which are also tests of `finnet-core`, are proven here with exact fractions. In two of them, so are the first rounds of the engine and of the paper.

## Build it

It needs [`elan`](https://github.com/leanprover/elan) and about 8 GB. Mathlib is downloaded compiled.

```bash
lake exe cache get
lake build --wfail
lake test
```

## License & Citation

Licensed under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE)). Redistributions must retain the attribution notices in [`NOTICE`](NOTICE), per Section 4(d) of the License. To cite it, use the metadata in [`CITATION.cff`](CITATION.cff).
