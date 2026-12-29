# Identity Fibres of Word Maps on Finite Nilpotent Groups of Class at Most Three Whose Sylow Third Layers Are Cyclic or Elementary Abelian of Rank Two: a Partial Case of the Amit Conjecture

Standalone Lean 4.35.0 + Mathlib formalization (`AmitClass3Rank2`) proving two partial cases of the Amit conjecture. Let `G` be a finite nilpotent group of nilpotency class at most `3`, let `w ∈ F_k` be a word in `k ≥ 1` letters, and let `N_w(1) = |{g ∈ G^k : w(g) = 1}|` be the size of the identity fibre of the word map.

- **Theorem 1 (`amit_class_three_rank_two_third_layer`):** If for every prime `p` and every Sylow `p`-subgroup `P` of `G` the third lower central term `[[P, P], P]` is cyclic or isomorphic to `C_p × C_p`, then `N_w(1) ≥ |G|^{k - 1}`.
- **Theorem 2 (`amit_class_three_cyclic_third_layer`):** If `[[G, G], G]` is cyclic, then `N_w(1) ≥ |G|^{k - 1}`.

All 2 of 2 compared theorems in `comparator.json` are proved unconditionally with zero `sorry` in the proved library, zero `native_decide`, zero external Lean barriers, and standard axioms `{propext, Classical.choice, Quot.sound}` only (`Challenge.lean` holds the 2 intentional Palomar Comparator `sorry` placeholders).

## Scope and Exclusions

- Commutators of subgroups use Mathlib's `⁅H, K⁆`; the third layer of a subgroup `S` is `⁅⁅S, S⁆, S⁆`. The word map is `FreeGroup.lift`, so `w(g)` substitutes `g i` for the `i`-th letter. `|G|` and `N_w(1)` are `Nat.card` values (both finite here), and `k - 1` is natural-number subtraction, which is exact because `k ≥ 1`.
- Only the identity fibre is claimed. Fibres `N_w(z)` over elements `z ≠ 1` (the stronger Amit-Ashurst form) are not claimed.
- Class `4` or more is not claimed. Within class at most `3`, Sylow third layers that are neither cyclic nor isomorphic to `C_p × C_p` (for example `C_p^3` or `C_4 × C_2`) are not claimed.
- The Amit conjecture for all finite nilpotent groups stays open; this package proves two partial cases of it.

## Module Layout

- `Challenge.lean` — standalone specification (3 definitions, 2 `sorry`-stubbed theorems).
- `Solution.lean` — imports the proved library; `comparator.json` compares its 2 theorems against `Challenge.lean`.
- `AmitClass3Rank2/Defs.lean` — the 3 definitions, verbatim as in `Challenge.lean`.
- `AmitClass3Rank2/{ClassThree, ClassTwoPower, Multilinear, SmithForm, WordReduction, DescendedBrackets}.lean` — commutator calculus in class at most `3`, the commutator and triple commutator as multilinear maps, the alternating Smith form of a word, and moving its exponent sum onto one letter.
- `AmitClass3Rank2/{Reduction, Lifting, SubgroupSlice}.lean` — reduction to Sylow subgroups, digit-by-digit lifting, and slices over an intermediate subgroup.
- `AmitClass3Rank2/{PolyMap, SupportBound, Cubic, Singular, HomDensity, PowerDensity, ScalarDensity, ScalarLift, SplitDensity, AbelianSampling, QuadraticLift}.lean` — polynomial maps on finite abelian `p`-groups, support bounds over prime fields, cubic forms and their singular zeros, and density bounds for the central equations.
- `AmitClass3Rank2/{AbsorbedPairs, CentralPairs*, OneDigit*, TailShiftOne, ExpandedSlice, EndpointSlice, UnitRowShift, CyclicAction, CyclicCount, CyclicUnitRow, Subcase13b, ProportionalDecomp, ProportionalCount, ProportionalWitness, SymplecticShear, RankTwoW*}.lean` — Sections 11 to 22 of the longer written source proof (cyclic third layer). See the accompanying written appendix. The section numbers here refer to the longer proof reproduced there.
- `AmitClass3Rank2/CyclicComplete.lean` — Theorem 2.
- `AmitClass3Rank2/{NoncyclicSetup, NoncyclicUnitPair, NoncyclicWeffOne, NoncyclicAbsorb*}.lean` — foundations for third layer `C_p × C_p` and its absorbable-pair, unit-pair and `w_eff = 1` branches (Section R13 including Corollary N17, Section 23.2 and Sections 25.1–25.2 of the accompanying appendix).
- `AmitClass3Rank2/Interm*.lean` — Sections 23 to 27 of the longer source proof (the intermediate regime for third layer `C_p × C_p`).
- `AmitClass3Rank2/RankTwoComplete.lean` — Theorem 1.
- `AmitClass3Rank2/Verify.lean` — 1344 standalone `#print axioms` queries on public proved theorems and lemmas, including both compared theorems.
- `AmitClass3Rank2/Sanity.lean` — 22 sanity lemmas: 2 hypothesis-satisfiability witnesses in the exact binder form of the compared theorems (the dihedral group of order 16 and its square, which have class exactly `3` and third layers `C_2` and `C_2 × C_2`), 2 stronger class-`3` witnesses, 14 affirmative and negative tests of the 3 specification definitions, and 4 helper lemmas.

## Source checksums

There are 100 Lean files. In the reader export, “shipped” in the
`sources_sha256` note in `READER_CHECKSUMS.json` refers to the 98 files
listed under `per_file_sha256` in `AmitClass3Rank2/receipt.json`.
The count `shipped_source_files` in `fidelity.json` has the same scope.
The other two files are the comparator entry points. `Challenge.lean`
states the specifications and `Solution.lean` imports the proofs.
Neither contributes to that aggregate digest.

## Prior Work and References

- Alon Amit and Uzi Vishne (2011), *Characters and solutions to equations in finite groups*, J. Algebra Appl. 10(4), 675-686, [doi:10.1142/S0219498811004690](https://doi.org/10.1142/S0219498811004690) (read in full; proofs not checked). It introduces the counting functions of words as class functions; it does not state the conjecture.
- Matthew Levy (2011), *On the probability of satisfying a word in nilpotent groups of class 2*, `arXiv:1101.4286` (Section 1 read).
- Ainhoa Iniguez Goizueta and Josu Sangroniz (2014), *Words and characters in finite p-groups*, `arXiv:1406.5395` (read in full, version 3; the class-two identity bound is Theorem 2.4). `sources/references-checked.md` quotes it.
- Matthew Levy (2016), *Enumerating fibres of commutator words over p-groups*, `arXiv:1602.04093` (Section 1 read).
- Rachel D. Camina, Ainhoa Iniguez, and Anitha Thillaisundaram (2020), *Word problems for finite nilpotent groups*, `arXiv:2005.03634` (Section 1 read).
- Rachel D. Camina, William Cocke, and Anitha Thillaisundaram (2022), *The Amit-Ashurst conjecture for finite metacyclic p-groups*, `arXiv:2201.04860`, [doi:10.1007/s40879-023-00644-x](https://doi.org/10.1007/s40879-023-00644-x) (Section 1 read; Section 2 read; Section 3 read). The written proof credits Section 3 for the polynomial method it uses to count solutions of one central equation. Lean proves the prime-field zero bound in `card_le_mul_card_zeros` and applies it in `card_zeros_cubic_linear_ge`.
- Harish Kishnani and Amit Kulshrestha (2023), *Automorphic word maps and Amit-Ashurst conjecture*, `arXiv:2309.09010`, [doi:10.1515/jgth-2023-0151](https://www.degruyterbrill.com/document/doi/10.1515/jgth-2023-0151/html) (Section 1 read, arXiv version).
- Shihao Wang and Zhiwei Zheng (2026), *Explicit Finite p-Group Counterexamples to the Amit-Ashurst Conjecture*, [Hexagon 2610.00563v1](https://hexagonmath.org/2610.00563v1) (Section 1 read, with Theorem 1.1; Remark 5.4 read; claims counterexamples to the stronger all-fibres statement in class 2, not to the identity-fibre bound; the construction was not checked).
- H. Zweiman (2026), *Word fibres over finite chain rings and the Amit-Ashurst conjecture for metacyclic groups*, unrefereed draft, [version of 9 September 2026](https://github.com/Hwzw/algebra-number-theory-drafts/blob/b84060823a0765d09085c810b809d4e8fbfab21e/papers/P38-chain-ring-word-fibres/manuscript.md) (theorem statements read; proofs not checked). It states the Amit-Ashurst bound for nilpotent metacyclic groups and for p-groups with an elementary abelian normal subgroup and cyclic quotient. For class-three groups in those families that also meet the respective third-layer hypotheses, the two Lean theorems independently prove the identity-fibre specialization.
- A. Ferudun (2026), *Exact Word-Map Distributions on Four-by-Four Unitriangular Groups*, [doi:10.5281/zenodo.23142917](https://doi.org/10.5281/zenodo.23142917) (read in full; proofs not checked). It states the Amit-Ashurst bound for the groups UT_4 over finite fields and an identity bound for full unitriangular groups of every dimension.
- Miklos Abert (2005), *On the probability of satisfying a word in a group*, [arXiv:math/0504312](https://arxiv.org/abs/math/0504312) (full text read; proofs not checked). Page 2 attributes the conjecture to Amit, from a manuscript then in preparation.
- William Cocke and Meng-Che Ho (2018), *The Probability Distribution of Word Maps on Finite Groups*, [arXiv:1807.07111](https://arxiv.org/abs/1807.07111) (Section 1 read; Theorem 8 read).
- T. Kasami and N. Tokura (1970), *On the weight structure of Reed-Muller codes*, IEEE Transactions on Information Theory 16(6), 752-759, [doi:10.1109/TIT.1970.1054545](https://doi.org/10.1109/TIT.1970.1054545) (abstract read; full text not read). It classifies the Reed-Muller codewords of weight less than twice the minimum weight. Two lemmas in the written proof of the case `p = 2`, `h = 3` with third layer `C_2 × C_2` (Lemmas N16a and N16b, Section R13.11.5 of the paper's appendix) concern this weight range. The written proof proves them directly, and no novelty is claimed for them.

The Lean proofs have no external citation hypotheses.

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Companion archive: <https://mathdiscoveries.org/results/amit-class3-third-layer-rank2>.

## Prior Work and Antecedents

- Dilpreet Kaur, Harish Kishnani, Amit Kulshrestha, "Word Images and Their Impostors in Finite Nilpotent Groups" ([arXiv:2205.15369](https://arxiv.org/abs/2205.15369)).
- Matthew Levy, "Word values in finite groups" ([doi:10.25560/23929](https://doi.org/10.25560/23929)).

### Word maps and commutators

- Sunil Kumar Prajapati and Rajat Kanti Nath, *On Generalized Commutator*, published as *On the number of solutions of a generalized commutator equation in finite groups* ([arXiv:1605.01264](https://arxiv.org/abs/1605.01264), [doi:10.1007/s10474-018-0863-2](https://doi.org/10.1007/s10474-018-0863-2)).
- Aner Shalev, *Probabilistically nilpotent groups* ([arXiv:1801.07197](https://arxiv.org/abs/1801.07197), [doi:10.1090/proc/13867](https://doi.org/10.1090/proc/13867)).
- Tzoor Plotnikov, *On Semi-Rational Groups* ([arXiv:1803.07120](https://arxiv.org/abs/1803.07120)).
- Tushar Kanta Naik, *On the probability distribution associated to commutator word map in finite groups II* ([arXiv:1805.00091](https://arxiv.org/abs/1805.00091), [doi:10.1080/00927872.2019.1570239](https://doi.org/10.1080/00927872.2019.1570239)).
- Sean Eberhard and Pavel Shumyatsky, *Probabilistically nilpotent groups of class two* ([arXiv:2108.02021](https://arxiv.org/abs/2108.02021), [doi:10.1007/s00208-023-02567-0](https://doi.org/10.1007/s00208-023-02567-0)).
- Vadim E. Levit and Robert Shwartz, *Higher Commutativity in Finite Groups, Rigidity, Extremal bounds, and Heisenberg-Type Families* ([arXiv:2605.17171](https://arxiv.org/abs/2605.17171)).
- Iker de las Heras, Tommaso Toti, and Matteo Vannacci, *Engel probability in wreath products of p-groups* ([arXiv:2607.11605](https://arxiv.org/abs/2607.11605)).
- Lorenzo Putignano and Matteo Vannacci, *Comparing word probabilities in finite groups* ([arXiv:2610.23100](https://arxiv.org/abs/2610.23100)).
- Daniel Keren, *A unipotent witness: vanishing orders of word maps on SU(2) and lengths in the lower central series* ([arXiv:2611.28382](https://arxiv.org/abs/2611.28382)).

### Polynomial zeros and congruences

- D. R. Heath-Brown, *Zeros of p-adic forms* ([arXiv:0805.0534](https://arxiv.org/abs/0805.0534), [doi:10.1112/plms/pdp043](https://doi.org/10.1112/plms/pdp043)).
- D. R. Heath-Brown, *A Note on the Chevalley–Warning Theorems* ([arXiv:1009.3764](https://arxiv.org/abs/1009.3764), [doi:10.1070/RM2011v066n02ABEH004744](https://doi.org/10.1070/RM2011v066n02ABEH004744)).
- David Brink, *Chevalley’s theorem with restricted variables* ([doi:10.1007/s00493-011-2504-z](https://doi.org/10.1007/s00493-011-2504-z)).
- Robert L. Surowka and Kenneth W. Regan, *Polynomials Modulo Composite Numbers: Ax-Katz type theorems for the structure of their solution sets* ([arXiv:1404.4852](https://arxiv.org/abs/1404.4852)).
- Pete L. Clark, Aden Forrow, and John R. Schmitt, *Warning’s Second Theorem with restricted variables* ([arXiv:1404.7793](https://arxiv.org/abs/1404.7793), [doi:10.1007/s00493-015-3267-8](https://doi.org/10.1007/s00493-015-3267-8)).
- Pete L. Clark, *Fattening up Warning's Second Theorem*, published as *Warning’s second theorem with relaxed outputs* ([arXiv:1506.06743](https://arxiv.org/abs/1506.06743), [doi:10.1007/s10801-018-0836-0](https://doi.org/10.1007/s10801-018-0836-0)).
- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi, and John R. Schmitt, *On zeros of a polynomial in a finite grid* ([arXiv:1508.06020](https://arxiv.org/abs/1508.06020), [doi:10.1017/S0963548317000566](https://doi.org/10.1017/S0963548317000566)).
- David J. Grynkiewicz, *A Generalization of the Chevalley-Warning and Ax-Katz Theorems with a View Towards Combinatorial Number Theory* ([arXiv:2208.12895](https://arxiv.org/abs/2208.12895), [doi:10.1007/s00493-023-00057-0](https://doi.org/10.1007/s00493-023-00057-0)).
- Pete L. Clark and Uwe Schauz, *Functional degrees and arithmetic applications II: The Group-Theoretic Prime Ax-Katz Theorem* ([arXiv:2305.01304](https://arxiv.org/abs/2305.01304)).
- Stephan Baier, Arkaprava Bhandari, and Anup Haldar, *Small solutions to inhomogeneous and homogeneous quadratic congruences modulo prime powers* ([arXiv:2406.12758](https://arxiv.org/abs/2406.12758), [doi:10.1007/s40993-026-00714-5](https://doi.org/10.1007/s40993-026-00714-5)).
- Samuel Griffiths, *Elementary local representation densities at all primes via lifting recursions* ([arXiv:2602.21070](https://arxiv.org/abs/2602.21070)).

### Bilinear forms and matrix spaces

- Joseph P. S. Kung, *Pfaffian structures and critical problems in finite symplectic spaces* ([doi:10.1007/BF02558472](https://doi.org/10.1007/BF02558472)).
- Clément Guérin, *Alternate modules are subsymplectic* ([arXiv:1604.07227](https://arxiv.org/abs/1604.07227)).
- Rod Gow, *Rank-related dimension bounds for subspaces of bilinear forms over finite fields* ([arXiv:1703.07266](https://arxiv.org/abs/1703.07266)).
- Michel Lavrauw and Tomasz Popiel, *The symmetric representation of lines in PG(𝔽³ ⊗ 𝔽³)* ([arXiv:1707.07323](https://arxiv.org/abs/1707.07323), [doi:10.1016/j.disc.2019.111775](https://doi.org/10.1016/j.disc.2019.111775)).
- Rod Gow, *Connections between rank and dimension for subspaces of bilinear forms* ([arXiv:1801.07529](https://arxiv.org/abs/1801.07529)).
- Clément de Seguins Pazzis, *On affine spaces of alternating matrices with constant rank* ([arXiv:2307.10347](https://arxiv.org/abs/2307.10347), [doi:10.1080/03081087.2024.2356827](https://doi.org/10.1080/03081087.2024.2356827)).
- Clément de Seguins Pazzis, *Spaces of matrices with few eigenvalues (II)* ([arXiv:2605.05849](https://arxiv.org/abs/2605.05849)).
- Paolo Santonastaso, *The Cooperstein conjecture and additive alternating d-codes* ([arXiv:2611.22622](https://arxiv.org/abs/2611.22622)).

### Reed–Muller and polar codes

- Tali Kaufman and Shachar Lovett, *The List-Decoding Size of Reed-Muller Codes* ([arXiv:0811.2356](https://arxiv.org/abs/0811.2356)).
- Claude Carlet and Patrick Solé, *The weight spectrum of two families of Reed-Muller codes* ([arXiv:2301.13497](https://arxiv.org/abs/2301.13497), [doi:10.1016/j.disc.2023.113568](https://doi.org/10.1016/j.disc.2023.113568)).
- Zicheng Ye, Yuan Li, Huazi Zhang, Jun Wang, Guiying Yan, and Zhiming Ma, *On the Weight Distribution of Weights Less than $2w_{\min}$ in Polar Codes* ([arXiv:2308.10024](https://arxiv.org/abs/2308.10024), [doi:10.1109/TCOMM.2024.3397795](https://doi.org/10.1109/TCOMM.2024.3397795)).
