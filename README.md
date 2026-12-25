# Books over Triangle-Free Cores Satisfy Tuza's Inequality: the Book Inequality and the Book Lemma in Lean 4

**Version 0.1.1** (Lean and Mathlib `v4.37.0`, Lean's module system; four theorems are stated in
`Challenge.lean` and declared in `Solution.lean` for registry comparison; version 0.1.1 is a
metadata- and documentation-only update over version 0.1.0, leaving all Lean files,
`comparator.json`, build files and scripts byte-identical).

Done: the four theorems are checked by Lean's kernel, `leanchecker` replay, an out-of-band axiom
audit, `lake comparator` and two second kernels (`./verify.sh` ends in `RESULT: PASS`). On 24
December 2026 an independent proof-blind statement check of the Lean statements against the
upstream file returned `MATCH / NON-VACUOUS (4/4)`, and an independent cross-family blind review
of the Lean proofs found no mathematical or kernel objection; its objections to the citations and
metadata of this file and of `formalization.yaml` were corrected in version 0.1.0, and version
0.1.1 clarifies the human-review status, Gupta template scope and opening scope wording following
registry editorial feedback (see **AI involvement**). The mathematical proof of the Book
Inequality comes from an earlier blind review. Author supervision: Nicolas Fernando Martini
supervised the workflow and authorized publication. Not done: separate human review (by the author
or an external expert) of the Lean source.

Erdős Problem #167 is [Tuza's conjecture](https://www.erdosproblems.com/167): every graph `G`
satisfies `τ(G) ≤ 2 ν(G)`, where `ν(G)` is the maximum number of pairwise edge-disjoint triangles
and `τ(G)` the minimum size of a set of edges meeting every triangle. The conjecture is **open**
and is **not** claimed here, nor is its `K₅`-free case (Question 12.4 of Gupta's 2026 preprint).

This repository proves in Lean 4 one uniform class of instances. A *book* `B(C)` over a graph `C`
with at least one edge consists of two adjacent hubs `u`, `v`, all the spokes from `u` and `v` to
the vertices of `C`, and the edges of `C`:

| Theorem | Statement |
|---|---|
| `Book167.book_inequality` | **Book Inequality.** For every finite simple graph `G` with an edge, `f G ≤ 2 * beta G - 1`: the minimum cost `2 * |S| + |F|` of a 2-cover `(S, F)` of `G` is less than twice the maximum size `beta G` of a 2-matching of `G` with no odd cycle |
| `Book167.book_lemma` | **Book Lemma.** For every triangle-free `C` with an edge, `tau (book C) ≤ 2 * nu (book C)` |
| `Book167.book_erdos_167` | the same in the shape of the upstream statement: if every triangle packing of `book C` has at most `k` members, `book C` can be made triangle-free by deleting at most `2 * k` edges |
| `Book167.K4_sharp` | **Sharpness.** The book over a single edge is `K₄`, with `tau = 2` and `nu = 1`, so the constant `2` cannot be improved |

The book `B(C)` over a non-empty triangle-free core is `K₅`-free (its largest clique is `{u, v}`
plus an edge of `C`), so the Book Lemma establishes Tuza's inequality uniformly for this family of
`K₅`-free graphs over arbitrary finite triangle-free cores with an edge. On bipartite cores, `B(C)`
is 4-colourable and is already covered by Aparna Lakshmanan, Bujtás and Tuza (2012); on
triangle-free cores with at most 6 vertices, the `t = 1` template case overlaps with Gupta's
computer checks (Proposition 7.1). Beyond those overlapping cases, the uniform theorem also covers
books over non-bipartite triangle-free cores of unbounded order, maximum degree and chromatic
number — lying outside the bounded-degree, bounded maximum-average-degree and `k`-colourable
classes listed under **Prior work**. For example `B(C₅ □ C₅)` has maximum degree `26`, chromatic
number `5` (a core vertex is adjacent to both hubs, so the core cannot use their two colours) and
average degree `202/27`, and it is non-planar and not chordal. As noted under **Prior work**,
broader mathematical novelty beyond the checked sources is not claimed.

**Author:** Nicolas Fernando Martini ([@rolottr](https://github.com/rolottr))

## The problem and the definitions

In [`FormalConjectures/ErdosProblems/167.lean`](https://github.com/google-deepmind/formal-conjectures/blob/92123779a5974d3bdd8e5b662b8e9f1fad8d816c/FormalConjectures/ErdosProblems/167.lean)
the conjecture is stated, over `SimpleGraph.IsTrianglePacking` and `SimpleGraph.CanBeMadeTriangleFree`
of [`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`](https://github.com/google-deepmind/formal-conjectures/blob/92123779a5974d3bdd8e5b662b8e9f1fad8d816c/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean),
as:

```lean
-- A problem of Tuza.
@[category research open, AMS 5, question]
theorem erdos_167 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
      (∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k) := by
  sorry
```

`Pinned.lean` binds the two definitions and the proposition word for word as
`SimpleGraph.IsTrianglePacking`, `SimpleGraph.CanBeMadeTriangleFree` and `Erdos167.erdos_167`
(at commit `92123779a5974d3bdd8e5b662b8e9f1fad8d816c`; file SHA-256
`d97b01624f6f3ac0d9e832044fad0c7a306717fb2f0776af910ca75a91d4c1f3` and
`fb8ad946714cd35fc818cbec09acca93eb3592147c5857c284985f6220e9902c`). `erdos_167` is a
definition here, not a theorem: it is open and nothing in this repository proves it.

The project definitions (`BookCore.lean`, `Book.lean`) are:

* `Is2Matching G M`: `M` is a set of edges of `G` in which every vertex has degree at most `2`.
* `Even2Matching G M`: a 2-matching whose edge set is the disjoint union of two matchings. A
  2-matching has this property exactly when it has no odd cycle (each component is a path or an
  even cycle), so this is the notion "2-matching without odd cycles" in a form that needs no walk
  API.
* `Is2Cover G S F`: every edge of `G` has an endpoint in `S` or lies in `F`; its cost is
  `2 * |S| + |F|`.
* `beta G`: the maximum size of an `Even2Matching` of `G`; `f G`: the minimum cost of a 2-cover.
* `IsTriangleCover G X`: the edge set `X` meets every triangle of `G`; `tau G` is its minimum size.
* `nu G`: the maximum size of a packing in the sense of the upstream `IsTrianglePacking`.
* `book C`: the book over `C`, on the vertex type `V ⊕ Bool`.

Conventions. All numbers are natural numbers and `-` is truncated subtraction, so `2 * beta G - 1`
is the ordinary difference because a graph with an edge has `beta G ≥ 1`. For an edgeless graph
`f`, `beta`, `tau` and `nu` are `0`; for a triangle-free graph `tau` and `nu` are `0` (the empty
set is a triangle cover and the empty family a triangle packing). The minimum in `tau` and the
maximum in `nu` are attained (`Sharp.lean` proves this for `nu`); isolated vertices of a core are
adjacent to the two hubs and to nothing else.

## What is Lean 4 kernel-verified

All 7 local modules (`Pinned`, `BookCore`, `BookInequality`, `Book`, `Sharp`, `Challenge`,
`Solution`) compile under Lean `v4.37.0` / Mathlib `v4.37.0` with zero warnings other than the
four `declaration uses 'sorry'` warnings of `Challenge.lean`. The six proof modules pass
`leanchecker` kernel replay, and the four public theorems and their four backing theorems
`book_inequality_thm`, `book_lemma_thm`, `book_erdos_167_thm`, `K4_sharp_thm` depend only on
`propext`, `Classical.choice` and `Quot.sound` (out-of-band audit, `scripts/lean_gate.py`). There
is no `sorry`, `admit`, `native_decide` or `axiom` in `Solution.lean` or in anything it imports.
The only `set_option` in the proof files is `maxRecDepth 8000` for the two finite checks on `K₄`.

### Proof overview

* **Book Inequality (`BookInequality.lean`, `book_inequality_thm`).** The proof is the ten-line
  argument of the blind reviewer Gemini Neon (see **Provenance**), which needs no
  triangle-freeness. Let `M` be a maximum `Even2Matching` of `G` and let `V₁`, `V₂` be the
  vertices of `M`-degree one and two, so that `2 * |M| = 2 * |V₂| + |V₁|`.
  * If `|V₁| ≥ 2` (`case_one`), take `S = V₂` and let `F` be the edges of `G` with both endpoints
    of `M`-degree at most one. Maximality of `M` (`no_augment`) forces every edge of `F` to join
    the two endpoints of one path component of `M`, so `2 * |F| ≤ |V₁|` and the cover `(V₂, F)`
    costs at most `2 * |M| - |V₁| / 2 ≤ 2 * |M| - 1`.
  * If `|V₁| = 0`, either some edge of `G` joins a vertex of `M`-degree zero to one of degree two
    — swap it into `M` (`even2_swap`), which keeps `M` maximum, and the first case applies — or
    every edge of `G` has both endpoints of degree two, and for an edge `xy` of `M` the cover
    `(V₂ \ {x, y}, {xy})` costs `2 * |M| - 3`.
  The parity `2 * |M| = 2 * |V₂| + |V₁|` (`handshake`) rules out `|V₁| = 1`.
* **Cover and packing witnesses (`Book.lean`).** A 2-cover `(S, F)` of a triangle-free `C` gives
  the triangle cover `{uv} ∪ {ux, vx : x ∈ S} ∪ F` of `book C`, of size `1 + 2 * |S| + |F|`
  (`bookCover`, `bookCover_meets`, `bookCover_card`): `uv` meets every triangle `uvx`, and a
  triangle `uxy` with `xy ∈ F` or `x ∈ S` is met by `xy`, `ux` or `vx`. A splitting of `M` into two
  matchings `red`, `blue` gives the packing `{uxy : xy ∈ red} ∪ {vxy : xy ∈ blue}` of size `|M|`
  (`bookPacking`, `isTrianglePacking_bookPacking`, `bookPacking_card`). Together with the Book
  Inequality this gives a cover of `book C` of size at most `2 * nu (book C)` (`book_cover_le`).
* **Book Lemma and upstream shape (`Book.lean`).** `book_lemma_thm` combines `book_cover_le` with
  `tau_le`; `book_erdos_167_thm` turns the cover into a set of edges whose deletion leaves
  `book C` triangle-free (`canBeMadeTriangleFree_of_cover`), which is the upstream
  `CanBeMadeTriangleFree (2 * k)`.
* **Sharpness (`Sharp.lean`).** On `Fin 2 ⊕ Bool` the adjacency of `book ⊤` has a computable
  `DecidableRel` instance, and `decide` checks in the kernel that no single edge meets all four
  triangles, that the hub edge and the core edge do, and that two triangles share two vertices.

## Provenance

* The **Book Inequality** was conjectured (for triangle-free cores) in the first-round note of
  24 December 2026, as was a false route to it through a max-cut lemma. In the blind review of
  that packet, **Gemini Neon (High)** falsified the max-cut lemma and **proved the Book
  Inequality unconditionally in ten lines**, for every graph with an edge. The Lean proof
  `book_inequality_thm` formalizes that proof. The credit for the theorem is the reviewer's.
* The cover and packing witnesses for books are from the first-round note (GLM 5.4 session), which
  also derived the Book Lemma for *bipartite* cores; that case is implied by the theorem of
  Aparna Lakshmanan, Bujtás and Tuza for 4-colourable graphs (a book over a bipartite core is
  4-colourable). The combination giving the Book Lemma for *every* triangle-free core was noted
  in the review and is formalized here.
* The notion of a 2-matching without odd cycles, the packing formula for the triangles meeting two
  hubs, and a template inequality (Lemma 6.3, inequality (4)) checked by computer on small graphs
  (Propositions 7.1 and 8.1) appear in Gupta's preprint (§6–§8). The Book Inequality
  (`Book167.book_inequality`) proves the `t = 1, R = F` case of that template inequality
  (`1 + f(G) ≤ 2 β(G)`, with the 2-matching packing taken over `E(G)` rather than restricted to a
  proper subset `R`) uniformly for every finite simple graph `G` with an edge; it does not prove
  Gupta's full template inequality for general `t` and `R`. No text of this repository is taken
  from the preprint.
* The upstream-shape theorem, the `K₄` sharpness example and the Lean 4 formalization
  (`BookCore.lean`, `BookInequality.lean`, `Book.lean`, `Sharp.lean`, `Challenge.lean`,
  `Solution.lean`) are new to this version. `K₄` as the example showing the constant `2` is
  sharp is classical and is formalized upstream as `erdos_167.variants.K4`; `K4_sharp` is an
  independent proof and does not import it.

## What is not claimed

Three kinds of statement appear in this repository and its companion research note, and only the
first is a theorem in the sense above:

| Kind | Statements | Evidence |
|---|---|---|
| Unconditional theorems, kernel-checked | `Book167.book_inequality`, `Book167.book_lemma`, `Book167.book_erdos_167`, `Book167.K4_sharp` | Lean kernel, gate, comparator, second kernels |
| Written proofs, not formalized, not independently reviewed | strict Book Inequality `f(C) ≤ 2 * beta C - 2`; strict Book Lemma `τ(B(C)) ≤ 2 ν(B(C)) - 1` | exact check on all triangle-free cores with at most 7 vertices |
| Finite evidence only | Tuza's inequality for graphs in which two vertices meet every triangle; the book-family cover lemma | exact checks through `n ≤ 7` and `n ≤ 5` respectively |

In particular, the following is not claimed.

* `erdos_167` (Tuza's conjecture) and its `K₅`-free case (Gupta, Question 12.4) remain open.
* The Book Lemma is a statement about one book. A general `K₅`-free graph does not decompose into
  edge-disjoint books; for an edge `uv` of a `K₅`-free graph the common neighbourhood
  `N(u) ∩ N(v)` induces a triangle-free graph `C`, and `B(C)` is the induced subgraph on
  `{u, v} ∪ (N(u) ∩ N(v))`, but triangles of `G` sharing an edge with a triangle of this `B(C)`
  need not lie inside it.
* Two strengthenings are **not** formalized and are not part of the compared theorems: a strict
  Book Lemma (`τ(B(C)) ≤ 2 ν(B(C)) - 1` for every core other than a single edge on two vertices,
  for which `τ = 2 ν`; so `τ = 2 ν` holds exactly for `K₄`), which rests on a written proof of
  `f(C) ≤ 2 * beta C - 2` for cores with at least two edges and on an exact check on all
  triangle-free cores with at most 7 vertices; and Tuza's inequality for *all* graphs in which some
  two vertices meet every triangle, which has only finite evidence (all such graphs with at most 7
  vertices). Both are recorded in the research repository, not here.

## Prior work

Prior-work search on **24 December 2026**. The bibliographic data and registry records below were
checked on **25 December 2026** against Crossref, arXiv, OpenAlex, publisher and preprint-server
pages, GitHub and the Palomar Registry (listed neutrally; no correctness claim is made about
third-party preprints, and none of these repositories was checked by us):

* **Zsolt Tuza**, *Conjecture*, in *Finite and Infinite Sets* (Eger, 1981), Colloq. Math. Soc.
  János Bolyai **37**, North-Holland, 1984, p. 888: poses the conjecture. The full paper is **Z.
  Tuza**, *A conjecture on triangles of graphs*, Graphs and Combinatorics **6** (1990), 373–380,
  [doi:10.1007/BF01787705](https://doi.org/10.1007/BF01787705). The problem page lists the problem
  under P. Erdős, *Problems and results in combinatorial analysis and graph theory*, Discrete Math.
  **72** (1988), 81–92.
* **P. E. Haxell**, *Packing and covering triangles in graphs*, Discrete Math. **195** (1999),
  251–254 (factor `66/23`); **L. Yi** ([arXiv:2608.23010](https://arxiv.org/abs/2608.23010),
  `63/22`); **Wang** ([arXiv:2609.13831](https://arxiv.org/abs/2609.13831), `165/59`): universal
  bounds. The registry records the universal bound `81/29` as `PALOMAR-2026-11-22-000018` and
  Haxell's bound as `PALOMAR-2026-12-18-000175`.
* **G. Chapuy, M. DeVos, J. McDonald, B. Mohar and D. Scheide**, *Packing triangles in weighted
  graphs*, SIAM J. Discrete Math. **28**(1) (2014), 226–239: an edge-weighted version of the
  conjecture, with improved bounds in terms of the fractional packing number.
* **J. Kahn and J. Park**, *Tuza's conjecture for random graphs*, Random Structures Algorithms
  **61**(2) (2022), 235–249: the conjecture for random graphs.
* **A. Gupta**, [arXiv:2608.06538](https://arxiv.org/abs/2608.06538) (maximum degree at most 7). Its
  Question 12.4 asks whether every `K₅`-free graph satisfies `τ ≤ 2 ν` and records that the core of an
  edge in a `K₅`-free graph is triangle-free. Its §6 defines the same 2-matchings without odd cycles,
  proves the packing formula for the triangles meeting two hubs (Lemma 6.2), and reduces the reducibility
  of an edge of codegree 5 or 6 to a template inequality (`t + |R| + 2 q(R) ≤ 2 p(R)`, Lemma 6.3,
  inequality (4)), verified by computer in Proposition 7.1 (6 vertices, `t = 1`, all graphs except
  `K₆`) and Proposition 8.1 (5 vertices, `t = 3`, 32 labelled graphs in 5 isomorphism classes).
  Here `Book167.book_inequality` proves the `t = 1, R = F` case (`1 + f(G) ≤ 2 β(G)`, with packing
  taken over `E(G)` rather than restricted to `R`) uniformly over every finite simple graph with an
  edge — it does not prove the full template inequality for general `t` and `R` — and overlaps with
  Gupta's Proposition 7.1 checks on triangle-free cores with at most 6 vertices.
  **Kandasamy** ([arXiv:2610.15269](https://arxiv.org/abs/2610.15269), maximum degree at most 10).
* **S. Aparna Lakshmanan, Csilla Bujtás and Zsolt Tuza**, *Small edge sets meeting all triangles of
  a graph*, Graphs and Combinatorics **28**(3) (2012), 381–392,
  [doi:10.1007/s00373-011-1048-8](https://doi.org/10.1007/s00373-011-1048-8) (4-colourable graphs);
  **G. Puleo** ([arXiv:1308.2211](https://arxiv.org/abs/1308.2211), maximum average degree below 7);
  **Fábio Botler, Cristina G. Fernandes and Juan Gutiérrez**, *On Tuza's conjecture for
  triangulations and graphs with small treewidth*, Discrete Math. **344**(4) (2021), Article 112281
  (treewidth at most 6).
* **L. Chahua and J. Gutiérrez**, [arXiv:2405.11409](https://arxiv.org/abs/2405.11409) (dense
  split, tripartite and 4-partite graphs); **Z. Liu and Q. Zeng**, [arXiv:2610.15539](https://arxiv.org/abs/2610.15539)
  (dense graphs).
* Split graphs: J. P. Traverso Gianini, *Tuza's conjecture for split graphs with a sufficiently
  large clique part*
  ([`jtraverso/tuza-norin-sun-palomar`](https://github.com/jtraverso/tuza-norin-sun-palomar),
  `PALOMAR-2026-12-04-000062`); the partial repositories
  [`rolottr/erdos-167-split-tuza`](https://github.com/rolottr/erdos-167-split-tuza) (clique part at
  most 10 in Lean) and [`Ovidio1988/Erdos-167-Tuza`](https://github.com/Ovidio1988/Erdos-167-Tuza)
  (outside degree at most four); and a claim for all split graphs by T. Hicks, *Tuza's Conjecture
  for Split Graphs*, Hexagon preprint `hexagon:2612.03200v1` (not an arXiv identifier),
  17 December 2026, [hexagonmath.org](https://hexagonmath.org/2612.03200v1), which its own page
  marks as primarily AI-generated and as not checked by a human.
* [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):
  the statement of `erdos_167`, the `3k` bound and the `K₄` example `erdos_167.variants.K4` (pull
  requests 6678 and 10444). The repository does not import it.

No Lean 4 formalization of Tuza's inequality for books over arbitrary triangle-free cores was
found on 24–25 December 2026 in erdosproblems.com, erdosproblems.ai, erdosproblemaday.com, the
formal-conjectures issues and pull requests, the Palomar Registry, GitHub and arXiv (first pass
24 December at 16:09 UTC, recheck at 21:52 UTC, and release-day recheck 25 December at 03:10 UTC).
This was not a full literature search, so novelty beyond these sources is not established.

## How to verify

Requires [elan](https://github.com/leanprover/elan) (toolchain `leanprover/lean4:v4.37.0`,
Mathlib `v4.37.0` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) and Python 3:

```sh
./verify.sh
```

`verify.sh` fetches the prebuilt Mathlib cache when it is missing, exports `LEAN_NUM_THREADS=1`,
and runs:

1. `python3 -I -B scripts/check_statements.py` — `Challenge.lean` copies the upstream proposition,
   the two upstream definitions and the fifteen project definitions word for word from the project
   files, and the four statements are identical in `Challenge.lean`, `Solution.lean` and the backing `*_thm`
   theorems (with four negative controls).
2. `lake env lean Challenge.lean` — exactly four `declaration uses 'sorry'` warnings and no other
   diagnostic.
3. `lake build Pinned BookCore BookInequality Book Sharp` and `lake build Solution`.
4. `python3 scripts/lean_gate.py` — source scan, build, pinned-package check, `leanchecker`
   kernel replay of the six proof modules, and the out-of-band axiom audit of the eight theorems.

It ends with `RESULT: PASS`. For registry comparison, `comparator.json` names the four public
theorems (`lake comparator --config comparator.json`). On 24 December 2026, on a fresh build, all
of the following passed on this tree: `verify.sh` (`RESULT: PASS`), `lake comparator` ("Your
solution is okay!"), and a second-kernel dry run (Lean export of both modules with the compared
theorems: `con-ron --verified` accepts all 9974 declarations of the `Solution` export and declines
the `Challenge` export for its use of `sorryAx`; `nanoda` accepts the `Solution` export under
strict axioms, 10790 declarations, and rejects the `Challenge` export).

GitHub Actions CI (`.github/workflows/verify.yml`) runs `bash verify.sh` on every push, tag and
pull request. `.github/workflows/palomar-preflight.yml` runs the registry's mechanical preflight.

## AI involvement

- **Proof of the Book Inequality:** Gemini Neon (High), in an independent blind review of the
  first-round packet (24 December 2026); the same review falsified the first round's max-cut lemma.
- **Cover and packing witnesses; bipartite-core book lemma:** GLM 5.4 (first round).
- **Lean 4 formalization, `Challenge.lean` / `Solution.lean`, `comparator.json`, packaging and
  this file:** GLM 5.4 (version 0.1.0). Checked by the mechanical gate, the textual identity check
  in `verify.sh`, `lake comparator` and the two second kernels.
- **Independent checks of version 0.1.0 (24 December 2026, Gemini Neon (High), a model family
  other than the one that wrote the Lean code):** a proof-blind statement check, which read
  `Challenge.lean`, `Pinned.lean`, `comparator.json` and the metadata but no proof file, confirmed
  that the three upstream declarations in `Pinned.lean` and `Challenge.lean` match the pinned
  upstream files word for word, audited the fifteen project definitions, found none of the four
  theorems vacuous, and returned `MATCH / NON-VACUOUS (4/4)`; it is a text comparison, not a Lean
  proof. A blind adversarial review of the Lean proofs, the `Challenge` / `Solution` split and the
  verification evidence, which also re-executed the exact-arithmetic verifier of the companion
  research packet and reproduced the author's digests, found no objection to the mathematics, the
  proofs or the kernel checks. Its objections concerned the citations and metadata of this file
  and of `formalization.yaml` (private internal names, bibliographic errors, missing credits,
  stale disclaimers); they are corrected, and the corrected text has not been reviewed again.
  Neither check covered the correctness of the third-party work cited under **Prior work**.
- **Version 0.1.1 metadata-only update (25 December 2026, Gemini Neon (High), authorized by
  Nicolas Fernando Martini):** updated `README.md`, `formalization.yaml`, `CITATION.cff` and
  `.github/workflows/palomar-preflight.yml` to resolve the Palomar editorial review of version
  0.1.0 (`review.reviewers` consistency, Gupta template `t = 1, R = F` scope, and qualified
  opening scope wording). Every `.lean` file, `comparator.json`, `lakefile.toml`,
  `lake-manifest.json`, `lean-toolchain`, `verify.sh` and `scripts/` remains byte-identical to
  version 0.1.0.
- **Human supervision and review status:** Nicolas Fernando Martini supervised the workflow and
  authorized publication of versions 0.1.0 and 0.1.1. No separate human review (by the author or
  an external expert) of the Lean source has been completed.

## Citation

See [`CITATION.cff`](CITATION.cff).

## License

Original code and Lean 4 proofs in this repository are licensed under the
[Apache License, Version 2.0](LICENSE) (`Copyright 2026 Nicolas Fernando Martini`).
`Pinned.lean` contains verbatim definitions from `google-deepmind/formal-conjectures` licensed
under the Apache License, Version 2.0; see [`NOTICE`](NOTICE) for full attribution.
