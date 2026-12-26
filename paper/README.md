# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certificates/h4p2.cpp` | Finite computation in Theorem N13 (p = 2, h = 4), Section R13.10 of appendix.md. | Section 10 | not run for this page |
| `paper/compute.py` | Exact finite checks for the class-three identity-fibre paper. | Section 10 | 6 s |
| `paper/figures/make_figures.py` | Draw the hero banner and the case-tree figure (static PNG files). | not named in the text | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.
The programs in C need a C compiler.

These files belong to the edition 2026-12-22-v3 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `bb95cf2b172a733daaecfe8bc56e702e76a9c03de74d908298ad201628ec20ba`; of this copy: `c32254b3aa5e6decc1e80fa4bccac6601f8d28d8a58eced199814d6519374ac3`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
