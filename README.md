# Improved Bounds for Three-Dimensional Euclidean Steinitz Walks and the Exact Constant c(3) = 3/2

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))  
**Date:** 30 December 2026  
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/steinitz-euclidean-walk/releases/tag/v1.0.0)  
**Zenodo DOI:** [`10.5281/zenodo.25807479`](https://doi.org/10.5281/zenodo.25807479)

## Summary

We prove a uniform displaced-endpoint bound for three-dimensional Euclidean Steinitz walks: for every q in [19/40, 1] and endpoints A, B in R^3 with |A|^2, |B|^2 <= q, every finite list of unit-ball vectors summing to B - A admits a permutation from A whose squared peak is at most q + 5/4 (uniformly sharp at every fixed q). Consequently sqrt(6)/2 <= S(3) <= sqrt(69/40) < 1.314 < 7/3 (strictly improving the upper bound on S(3)) and c(3) = 3/2 exactly (settling the prescribed-endpoint problem in dimension 3). We also prove S(3)^2 <= 3/2 for all zero-sum lists of at most 7 steps and exhibit a length-8 obstruction to shortest central splits, supported by 48 stock Lean v4.37.1 declarations across 7 module-mode files.

## Repository Layout

- `paper/steinitz-euclidean-walk.tex` and `paper/steinitz-euclidean-walk.pdf`: archival manuscript (30 December 2026).
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: Lean 4.37.1 formalization.
- `verify/`: deterministic verification scripts.

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem reported as formally verified was independently checked by the unmodified stock Lean 4.37.1 kernel and `leanchecker` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original verification code and companion data are licensed under the MIT License (see `LICENSE`).
