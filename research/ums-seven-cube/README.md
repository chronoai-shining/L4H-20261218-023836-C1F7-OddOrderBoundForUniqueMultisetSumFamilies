# Unique multiset sums in the elementary abelian group of order 343

The largest unique multiset-sum family in $(\mathbb Z/7\mathbb Z)^3$ has seven entries. The existence theorem uses zero and the two multiples $e_i,3e_i$ of each coordinate vector. The upper bound is a special case of Genkin's odd-order conjecture. [Genkin, Conjecture 22](https://arxiv.org/pdf/2612.19109v1) · [Lean4Human issue](https://github.com/lean4human/L4H-20261218-023836-C1F7-OddOrderBoundForUniqueMultisetSumFamilies/issues/5)

Any eight-entry UMS family has $2^7$ distinct anchored subset sums, so its anchored differences span all three dimensions. The normalization selects four entries forming an affine basis and sends them to zero and the three coordinate vectors. Every extension of a representative has a checked multiplicity collision or a surjective affine map from a representative at the next size. These maps preserve the possibility of further extensions. The last stage validates collisions for all choices from every seven-entry representative.

| Entries | Four | Five | Six | Seven | Eight |
| --- | ---: | ---: | ---: | ---: | ---: |
| Representatives | 1 | 7 | 67 | 41 | 0 |

The C++ search produces the representative lists. A separate Python script generates the multiplicity and affine-map witnesses. Lean treats both as data and checks all 39,788 extensions. The final upper bound also checks reduction from longer families to their first eight entries.

## Replay

Use Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. From a Lake environment with that Mathlib dependency compiled, place its library directories on LEAN_PATH, then run the following command from the topic checkout.

~~~sh
bash research/ums-seven-cube/replay.sh
~~~

The script compiles the topic's admitted Target module and the research modules with trust level zero. It checks the witness in RankThreeWitness.lean and prints the axiom dependencies for the upper bound in NormalizedEight.lean. The two largest certificate stages can take several minutes each.

The replay uses the committed certificate data. To regenerate the data from the search, run the following commands from this directory.

~~~sh
clang++ -O3 -std=c++17 orbit_scan.cpp -o orbit_scan
./orbit_scan > affine-orbit-representatives.txt 2> affine-orbit-counts.log
python3 generate-orbit-certificates.py
~~~

The original implementation and explanation are licensed under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
