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
- `AmitClass3Rank2/{AbsorbedPairs, CentralPairs*, OneDigit*, TailShiftOne, ExpandedSlice, EndpointSlice, UnitRowShift, CyclicAction, CyclicCount, CyclicUnitRow, Subcase13b, ProportionalDecomp, ProportionalCount, ProportionalWitness, SymplecticShear, RankTwoW*}.lean` — Sections 11 to 22 of the longer written source proof (cyclic third layer). That proof is kept with the finding in `evidence/proofs/` (15 files); section numbers in this list refer to it, not to the paper.
- `AmitClass3Rank2/CyclicComplete.lean` — Theorem 2.
- `AmitClass3Rank2/{NoncyclicSetup, NoncyclicUnitPair, NoncyclicWeffOne, NoncyclicAbsorb*}.lean` — foundations for third layer `C_p × C_p` and its absorbable-pair, unit-pair and `w_eff = 1` branches (Section 13, Corollary N17 and Section 25.1 of the longer source proof).
- `AmitClass3Rank2/Interm*.lean` — Sections 23 to 27 of the longer source proof (the intermediate regime for third layer `C_p × C_p`).
- `AmitClass3Rank2/RankTwoComplete.lean` — Theorem 1.
- `AmitClass3Rank2/Verify.lean` — 1344 standalone `#print axioms` queries on public proved theorems and lemmas, including both compared theorems.
- `AmitClass3Rank2/Sanity.lean` — 22 sanity lemmas: 2 hypothesis-satisfiability witnesses in the exact binder form of the compared theorems (the dihedral group of order 16 and its square, which have class exactly `3` and third layers `C_2` and `C_2 × C_2`), 2 stronger class-`3` witnesses, 14 affirmative and negative tests of the 3 specification definitions, and 4 helper lemmas.

## Prior Work and References

- Alon Amit and Uzi Vishne (2011), *Characters and solutions to equations in finite groups*, J. Algebra Appl. 10(4), 675-686, [doi:10.1142/S0219498811004690](https://doi.org/10.1142/S0219498811004690) (read in full; proofs not checked). It introduces the counting functions of words as class functions; it does not state the conjecture.
- Matthew Levy (2011), *On the probability of satisfying a word in nilpotent groups of class 2*, `arXiv:1101.4286` (Section 1 read).
- Ainhoa Iniguez Goizueta and Josu Sangroniz (2014), *Words and characters in finite p-groups*, `arXiv:1406.5395` (Sections 1, 2 and 3 read; the class-two identity bound is Theorem 2.4).
- Matthew Levy (2016), *Enumerating fibres of commutator words over p-groups*, `arXiv:1602.04093` (Section 1 read).
- Rachel D. Camina, Ainhoa Iniguez, and Anitha Thillaisundaram (2020), *Word problems for finite nilpotent groups*, `arXiv:2005.03634` (Section 1 read).
- Rachel D. Camina, William Cocke, and Anitha Thillaisundaram (2022), *The Amit-Ashurst conjecture for finite metacyclic p-groups*, `arXiv:2201.04860`, [doi:10.1007/s40879-023-00644-x](https://doi.org/10.1007/s40879-023-00644-x) (Section 1 read; Section 2 read; Section 3 read). The counting of one central equation by the polynomial method of its Section 3 is credited to this paper.
- Harish Kishnani and Amit Kulshrestha (2023), *Automorphic word maps and Amit-Ashurst conjecture*, `arXiv:2309.09010`, [doi:10.1515/jgth-2023-0151](https://www.degruyterbrill.com/document/doi/10.1515/jgth-2023-0151/html) (Section 1 read, arXiv version).
- Shihao Wang and Zhiwei Zheng (2026), *Explicit Finite p-Group Counterexamples to the Amit-Ashurst Conjecture*, [Hexagon 2610.00563v1](https://hexagonmath.org/2610.00563v1) (Section 1 read, with Theorem 1.1; Remark 5.4 read; claims counterexamples to the stronger all-fibres statement in class 2, not to the identity-fibre bound; the construction was not checked).
- H. Zweiman (2026), *Word fibres over finite chain rings and the Amit-Ashurst conjecture for metacyclic groups*, unrefereed draft, [version of 9 September 2026](https://github.com/Hwzw/algebra-number-theory-drafts/blob/b84060823a0765d09085c810b809d4e8fbfab21e/papers/P38-chain-ring-word-fibres/manuscript.md) (theorem statements read; proofs not checked). It states the Amit-Ashurst bound for nilpotent metacyclic groups and for p-groups with an elementary abelian normal subgroup and cyclic quotient. For class-three groups of those kinds it overlaps the identity bound proved here.
- A. Ferudun (2026), *Exact Word-Map Distributions on Four-by-Four Unitriangular Groups*, report AMR-011-0049, [doi:10.5281/zenodo.23142917](https://doi.org/10.5281/zenodo.23142917) (read in full; proofs not checked). It states the Amit-Ashurst bound for the groups UT_4 over finite fields and an identity bound for full unitriangular groups of every dimension.
- Miklos Abert (2005), *On the probability of satisfying a word in a group*, [arXiv:math/0504312](https://arxiv.org/abs/math/0504312) (full text read; proofs not checked). Page 2 attributes the conjecture to Amit, from a manuscript then in preparation.
- William Cocke and Meng-Che Ho (2018), *The Probability Distribution of Word Maps on Finite Groups*, [arXiv:1807.07111](https://arxiv.org/abs/1807.07111) (Section 1 read; Theorem 8 read).
- T. Kasami and N. Tokura (1970), *On the weight structure of Reed-Muller codes*, IEEE Transactions on Information Theory 16(6), 752-759, [doi:10.1109/TIT.1970.1054545](https://doi.org/10.1109/TIT.1970.1054545) (abstract read; full text not read). It classifies the Reed-Muller codewords of weight less than twice the minimum weight. Two lemmas in the written proof of the case `p = 2`, `h = 3` with third layer `C_2 × C_2` (Lemmas N16a and N16b, Section R13.11.5 of the paper's appendix) are special cases. The written proof proves them directly, and no novelty is claimed for them.

The Lean proofs have no external citation hypotheses.

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Companion archive: <https://mathdiscoveries.org/results/amit-class3-third-layer-rank2>.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
