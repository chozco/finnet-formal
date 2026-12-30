# `finnet-formal`

Lean 4 proofs of the two rules that [`finnet-core`](https://github.com/chozco/finnet-core) uses for contagion between banks: who stops paying (Eisenberg and Noe, 2001) and how much equity the network destroys (DebtRank, as of Bardoscia et al., 2015).

**There are no proofs here yet.**

## What it will not say

It will prove properties of the rules, over exact real numbers. It will not prove that the Rust code is right: the code works with rounded numbers, and its own tests cover it. Forced sales of securities are out.

## License & Citation

Licensed under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE)). Redistributions must retain the attribution notices in [`NOTICE`](NOTICE), per Section 4(d) of the License. To cite it, use the metadata in [`CITATION.cff`](CITATION.cff).
