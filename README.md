# The asymptotic list acyclic edge coloring conjecture

Qian Peng and Peiwei Wu · December 9, 2026 · Version 1.0.0

For every $E>0$, there is a degree threshold $D_E$ such that every finite simple graph of maximum degree at most $D\ge D_E$ admits a proper acyclic edge coloring from arbitrary lists of $\lfloor(1+E)D\rfloor$ colors. The degree threshold is uniform in graph order and in the union of the lists. Together with the incident-edge lower bound, this gives $\operatorname{ch}'_a(G)=(1+o(1))\Delta(G)$.

[Read the paper](asymptotic_list_acyclic_edge_coloring.pdf) · [LaTeX source](asymptotic_list_acyclic_edge_coloring.tex) · [Citation metadata](CITATION.cff)

## Proof

A color missing at both ends of a blank edge can still close a bichromatic square. The paper constructs a partial list coloring in which a positive fraction of each edge's colors are safe against short alternating paths. The fraction depends only on the list surplus. The proof uses an independent sample of test colors at the edge and checks incidence cycles through the virtual factors used by each test.

Joint bounds on prescribed assignments and vacancies control the cost of erasing entire bichromatic cycles and long alternating paths. An erasure witness shares no edge with the surviving coloring. This separation bounds the number of cycles with exactly two blanks, and a variable local lemma completes the coloring from the original lists. The sampling, selection, path counts, and completion are proved in the paper. The corresponding ordinary-palette construction is described in [Peng and Wu, *The asymptotic acyclic edge coloring conjecture* (version 1.1.0)](https://doi.org/10.5281/zenodo.24997942).

The correspondence section gives three countermodels. Adjacent matchings can lose equality on opposite edges of a square. Representing each conflict by a binary factor can remove all candidates at a job of an identity-covered star. Under nontransitive all-pairs matchings, a fixed alternating prefix can have $D-1$ forward extensions per step. The numerical asymptotic question for the all-pairs conventions remains open.

## Finite verification

The standalone verifier runs in one thread on Python 3.8 or later, using only the standard library. It writes a sorted, deterministic JSON report. The existence proof and its uniform estimates are analytic. [Verifier](verify_list_acyclic_edge.py) · [Recorded results](verification_summary.json)

| Check | Scope |
| --- | --- |
| Exact selection and branch supports | All 78,125 tape outcomes on a seven-assignment incidence tree realized by variable lists. Exact integer weights test 14 selection marginals, 20 directed willingness probabilities and every indicator pattern for the three- and four-center relaxations. Seeded trees test tape disjointness at neighboring and distant centers. |
| Virtual inspection | A five-vertex graph realizes an eight-step incidence cycle through a virtual square factor. A second host checks all five tape-intersection cases, and an added connection tests the first return to the common job. |
| Parameters | Five surplus values from 1 to 1/100. Outward rounding encloses the exponential in the safe density. Rational tail bounds choose the two cutoffs and certify the four completion charges. Large calendars are checked in exponent form. The displayed values of $D$ test rounding and deletion slack only. |
| Completion counts | All 64 subcolorings of a proper $K_{2,3}$ coloring give 144 rooted two-hole cycle incidences, representing 114 distinct subcoloring–root tests. On $K_{3,3}$ the program enumerates all 15 simple cycles for each of 150 seeded partial colorings, checking 573 positive fixed-pair counts and 2,992 aggregate bounds. |
| Countermodels | Exhaustive partition-size and star-subset counts, square fans of degrees 4, 8 and 16, twisted square covers, and explicit nontransitive tree matchings. |
| Variable-list samples | Three seeded $K_{80,80}$ samples use lists of 120 drawn from 360 labels, three selection rounds and incidence cutoffs 6 and 130. The smaller cutoff exercises the rule outside the tree-neighborhood hypothesis. The program checks list membership, properness and square avoidance directly. Two intersecting erasure witnesses test stopping at the first shared assignment. A separate long path is erased in full. |

The following choices illustrate the parameter hierarchy. The verifier rounds the displayed safe densities and uses rational upper bounds on the geometric tails to choose the even cutoffs.

| Surplus $E$ | Inspection probability bound $h_\alpha$ | Two-blank cutoff $h$ | Short-cycle cutoff $g$ |
| --- | ---: | ---: | ---: |
| 1 | 4.2484e-20 | 1,712 | 1,850 |
| 1/2 | 4.2484e-20 | 1,712 | 1,850 |
| 1/4 | 5.5705e-38 | 5,258 | 5,544 |
| 1/10 | 7.8452e-91 | 27,176 | 27,930 |
| 1/100 | 1.5944e-874 | 2,356,928 | 2,366,976 |

To regenerate the recorded results in this directory, run

~~~sh
OMP_NUM_THREADS=1 python3 -B verify_list_acyclic_edge.py
~~~

The standard-output mode supports byte-for-byte comparison.

~~~sh
OMP_NUM_THREADS=1 python3 -B verify_list_acyclic_edge.py --output - | cmp verification_summary.json -
~~~

## Build and integrity

The LaTeX source includes its figure and bibliography. The distributed PDF uses Tectonic 0.17.0. To reproduce its build timestamp, set the source date to midnight UTC on December 9, 2026. The manifest covers all eight distributed files other than the manifest itself.

~~~sh
SOURCE_DATE_EPOCH=1796774400 tectonic asymptotic_list_acyclic_edge_coloring.tex
shasum -a 256 -c SHA256SUMS.txt
~~~

## Authors and license

Qian Peng is the corresponding author at qianpeng@student.unimelb.edu.au. The 2020 Mathematics Subject Classification is 05C15 (primary) and 05D40 (secondary). [Qian Peng’s ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu’s ORCID](https://orcid.org/0009-0008-3096-1669)

The manuscript, figure, documentation and verification summary use Creative Commons Attribution 4.0 International. The verification program is distributed under the MIT License and carries its own license notice. [License terms](LICENSE)

