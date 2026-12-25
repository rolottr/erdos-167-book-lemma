# Tuza's Inequality for Books over Triangle-Free Cores and for Graphs with Two Vertices Meeting Every Triangle in Lean 4

**Version 0.2.1** (Lean and Mathlib `v4.37.0`, Lean's module system; nine theorems are stated in
`Challenge.lean` and declared in `Solution.lean` for registry comparison; docstring, README and
metadata-only update to version 0.2.0 with zero changes to any Lean theorem statement, definition
or proof term).

Done: the nine theorems are checked by Lean's kernel, `leanchecker` replay, an out-of-band axiom
audit, `lake comparator` and two second kernels (`./verify.sh` ends in `RESULT: PASS`). A model
family other than the one that wrote the Lean code (Gemini Neon (High)) has checked both versions.
For the four theorems of version 0.1.0, a proof-blind statement check of the Lean statements
against the upstream file returned `MATCH / NON-VACUOUS (4/4)` on 24 December 2026, and a
cross-family blind review of the Lean proofs found no mathematical or kernel objection. For all
nine theorems of version 0.2.0, a proof-blind statement check returned `MATCH / NON-VACUOUS (9/9)`
on 25 December 2026, and a cross-family blind adversarial review of the Lean proofs, the Gate-0
packet and the kernel and comparator evidence found no mathematical or kernel objection. The objections of these reviews concerned the citations and metadata of this file and of
`formalization.yaml`; they are corrected, and version 0.2.1 further revises docstrings, this file
and `formalization.yaml` to address the Palomar editorial review of version 0.2.0 without touching
any Lean theorem statement, definition or proof term (the revised text has not been reviewed again;
see **AI involvement**). The mathematical proof of the Book Inequality comes from the first blind
review. Not done: review by a human expert of any part.

Erdős Problem #167 is [Tuza's conjecture](https://www.erdosproblems.com/167): every graph `G`
satisfies `τ(G) ≤ 2 ν(G)`, where `ν(G)` is the maximum number of pairwise edge-disjoint triangles
and `τ(G)` the minimum size of a set of edges meeting every triangle. The conjecture is **open**
and is **not** claimed here, nor is its `K₅`-free case (Question 12.4 of Gupta's 2026 preprint).

This repository proves in Lean 4 Tuza's inequality for two nested classes of instances: the books
over triangle-free cores, and the graphs in which two vertices meet every triangle, a class that
contains them. A *book* `B(C)` over a graph `C` with at least one edge consists of two adjacent
hubs `u`, `v`, all the spokes from `u` and `v` to the vertices of `C`, and the edges of `C`.
Version 0.2.0 adds the strict form of the Book Lemma, its equality case, and a theorem for every
graph in which two vertices meet every triangle:

| Theorem | Statement |
|---|---|
| `Book167.book_inequality` | **Book Inequality.** For every finite simple graph `G` with an edge, `f G ≤ 2 * beta G - 1`: the minimum cost `2 * |S| + |F|` of a 2-cover `(S, F)` of `G` is less than twice the maximum size `beta G` of a 2-matching of `G` with no odd cycle |
| `Book167.book_lemma` | **Book Lemma.** For every triangle-free `C` with an edge, `tau (book C) ≤ 2 * nu (book C)` |
| `Book167.book_erdos_167` | the same in the shape of the upstream statement: if every triangle packing of `book C` has at most `k` members, `book C` can be made triangle-free by deleting at most `2 * k` edges |
| `Book167.K4_sharp` | **Sharpness.** The book over a single edge is `K₄`, with `tau = 2` and `nu = 1`, so the constant `2` cannot be improved |
| `Book167.strict_book_lemma` | **Strict Book Lemma.** For every triangle-free `C` with an edge and more than two vertices, `tau (book C) ≤ 2 * nu (book C) - 1` |
| `Book167.book_equality_iff` | **Equality.** For every triangle-free `C` with an edge, `tau (book C) = 2 * nu (book C)` if and only if `C` has exactly two vertices |
| `Book167.strict_book_erdos_167` | the Strict Book Lemma in the shape of the upstream statement: if every triangle packing of `book C` has at most `k` members, `book C` can be made triangle-free by deleting at most `2 * k - 1` edges |
| `Book167.two_hub` | **Two-Hub Theorem.** For every graph `G` with two distinct vertices `u`, `v` that meet every triangle, `tau G ≤ 2 * nu G` |
| `Book167.two_hub_erdos_167` | the same in the shape of the upstream statement: if every triangle packing of such a `G` has at most `k` members, `G` can be made triangle-free by deleting at most `2 * k` edges |

The book `B(C)` over a non-empty triangle-free core is `K₅`-free (its largest clique is `{u, v}`
plus an edge of `C`), so the Book Lemma gives instances of the `K₅`-free case. These instances are
not all new, and the overlaps are stated here first. Books over triangle-free cores with at most
six vertices are covered by the `t = 1` template inequality that Proposition 7.1 of Gupta's
preprint verifies by computer (for every graph on six vertices other than `K₆`). Books over
bipartite cores are 4-colourable, so they are covered by the theorem of Aparna Lakshmanan, Bujtás
and Tuza (2012). For two *non-adjacent* vertices meeting every triangle, the Two-Hub Theorem is a
case of Corollary 1.2 of the preprint of Jandhyala and, when all spokes from both hubs to the
remaining vertices are present (the join of an independent set of two vertices with a triangle-free
graph), of Theorem 1.9 of Puleo (2017). Beyond
these overlaps the results drop the size, colouring and adjacency restrictions: the Book Lemma
covers books over an *arbitrary* triangle-free core, including cores with unbounded maximum degree
and chromatic number, which lie outside the classes settled by the bounded-degree, bounded
maximum-average-degree and `k`-colourable results listed under **Prior work**. For example
`B(C₅ □ C₅)` has maximum degree `26`, chromatic number `5` (a core vertex is adjacent to both hubs,
so the core cannot use their two colours) and average degree `202/27`, and it is non-planar and
not chordal. Whether the results are new beyond these overlaps is not established: the search of
24 and 25 December 2026 was not a full literature search (**Prior work**).

The Two-Hub Theorem generalizes the Book Lemma in two directions. If the two vertices `u`, `v` are
adjacent, `G − {u, v}` is triangle-free and `G` is a subgraph of the book over it: a book in which
spokes may be missing. The Book Lemma does not cover these graphs (removing spokes can lower `ν`
without lowering `τ`). If `u` and `v` are not adjacent, `{u, v}` is an *independent* set meeting
every triangle: a case of Corollary 1.2 of Jandhyala's preprint, and, when all spokes are present,
of Puleo's theorem for joins of an independent set with a triangle-free graph (see
**Provenance**). The Lean proof does not distinguish the two cases. Every graph with two vertices
meeting every triangle is `K₅`-free, so these are further instances of the `K₅`-free case.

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

The project definitions (`BookCore.lean`, `Book.lean`, `TwoHub.lean`) are:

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
* `HubPair G u v`: every triangle of `G` contains `u` or `v`.

Conventions. All numbers are natural numbers and `-` is truncated subtraction, so `2 * beta G - 1`
is the ordinary difference because a graph with an edge has `beta G ≥ 1`, and `2 * k - 1` is the
ordinary difference in `strict_book_erdos_167` because a book over a core with an edge has a
triangle and hence `k ≥ 1`. For an edgeless graph `f`, `beta`, `tau` and `nu` are `0`; for a
triangle-free graph `tau` and `nu` are `0` (the empty set is a triangle cover and the empty family a
triangle packing). The minimum in `tau` and the maximum in `nu` are attained (`Sharp.lean` proves
this for `nu`; `StrictBook.lean` for `tau`); isolated vertices of a core are adjacent to the two
hubs and to nothing else. The theorems of version 0.2.0 are stated with the cardinality of the
vertex type of the core: `strict_book_lemma` and `strict_book_erdos_167` assume `Fintype.card V ≠ 2`
and `book_equality_iff` characterizes equality by `Fintype.card V = 2`. A core consisting of a
single edge and isolated vertices satisfies the strict inequality (`tau = 2`, `nu = 2` for at least
one isolated vertex), so "more than two vertices" is weaker than "at least two edges" and is the
right hypothesis. A graph with a hub pair can have any number of isolated vertices; `two_hub`
needs no hypothesis on edges, and in particular it is not assumed that the hub edge or any spoke
exists. `K4book` is the book over the complete graph on `Fin 2`.

## What is Lean 4 kernel-verified

All 9 local modules (`Pinned`, `BookCore`, `BookInequality`, `Book`, `Sharp`, `TwoHub`, `StrictBook`,
`Challenge`, `Solution`) compile under Lean `v4.37.0` / Mathlib `v4.37.0` with zero warnings other
than the nine `declaration uses 'sorry'` warnings of `Challenge.lean`. The seven proof modules
and `Solution` (eight modules in all) pass `leanchecker` kernel replay, and the nine public
theorems and their nine backing theorems
`book_inequality_thm`, `book_lemma_thm`, `book_erdos_167_thm`, `K4_sharp_thm`, `strict_book_lemma_thm`,
`book_equality_iff_thm`, `strict_book_erdos_167_thm`, `two_hub_thm`, `two_hub_erdos_167_thm` depend
only on `propext`, `Classical.choice` and `Quot.sound` (out-of-band audit, `scripts/lean_gate.py`).
There is no `sorry`, `admit`, `native_decide` or `axiom` in `Solution.lean` or in anything it
imports. The only `set_option` in the proof files is `maxRecDepth 8000` for the two finite checks on
`K₄`.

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
  `DecidableRel` instance. For `tau = 2`, `decide` checks in the kernel that at most one edge
  cannot cover all triangles (`K4book_not_one_edge`) and that the hub edge together with the core
  edge does cover them (`K4book_cover_two`). For `nu = 1`, the packing upper bound
  (`K4book_packing_le_one`) does not use `decide`: it argues from the cardinalities of the
  intersection and union of two three-element sets on four vertices
  (`Finset.card_inter_add_card_union`), while the singleton packing
  `{{inr false, inl 0, inl 1}}` (`K4book_singleton_packing`) supplies the lower bound.
* **Two-Hub Theorem (`TwoHub.lean`, `two_hub_thm`).** Let `u`, `v` meet every triangle, `A = N(u) ∖ {v}`,
  `B = N(v) ∖ {u}`. The triangles are `uvx` with `x ∈ A ∩ B` (present only when `uv` is an edge of
  `G`), `{u} ∪ e` with `e` an edge inside `A`, and `{v} ∪ e` with `e` an edge inside `B`. A *pair*
  is a matching `Ra` inside `A` together with a matching `Rb` inside `B` sharing no edge with `Ra`;
  its triangles `{u} ∪ e`, `{v} ∪ e` are pairwise edge-disjoint, so `nu G` is at least `|Ra| + |Rb|`
  (`pairNum`, `pair_spec`, `isTrianglePacking_hubPacking`). A pair of maximum size admits neither an
  added edge (`no_add_a`, `no_add_b`) nor an exchange (`pair_exchange`). Its *front* `F'` is the set
  of its edges that lie inside both `A` and `B` and whose vertices lie on no edge of the other
  matching. The cover `hubCover` consists of the spokes at the vertices of the pair off the front,
  the edges of the front, and the hub edge `uv` if `uv` is an edge and either `F'` is nonempty or a
  common neighbour `x ∈ A ∩ B` lies off both `Ra` and `Rb`. Each matching contributes two spokes
  per edge before the front is accounted for, so `hubCover` has at most
  `2 * (|Ra| + |Rb|) - |F'| + t'` edges (`hubCover_card_le`), where `t' ∈ {0, 1}` indicates whether
  the cover includes `uv`, and meets every triangle (`hubCover_meets`, through `side_meets`,
  `t_meets` and `front_helper`). When `t' = 0`, the cover has at most `2 * (|Ra| + |Rb|)` edges and
  the packing has size `|Ra| + |Rb|`. When `t' = 1`, either `uv` is an edge and some common
  neighbour `x ∈ A ∩ B` lies off both matchings `Ra` and `Rb` — in which case the triangle `uvx` is
  available and increases the packing size to `|Ra| + |Rb| + 1` (`isTrianglePacking_insert_T`) — or
  no such `x` exists, forcing `|F'| ≥ 1` so the front saves at least one edge and the cover has
  size at most `2 * (|Ra| + |Rb|)`. In every case `tau G ≤ 2 * nu G`. The proof uses neither that
  `u`, `v` are adjacent nor that any spoke exists. The hubs of a book meet every triangle
  (`book_hubPair`), so the Book Lemma follows a second time (`book_lemma_of_two_hub`).
* **Strict Book Lemma (`StrictBook.lean`, `strict_book_lemma_thm`).** A *general cover* of `book C`
  consists of `u`-spokes at a set `Su` of core vertices, `v`-spokes at a separate set `Sv` of core
  vertices, some core edges `F`, and an optional extra edge set `E0` (empty or containing the hub
  edge `uv`) (`genCover`, `genCover_meets`, `genCover_card`). Let `M` be a maximum 2-matching of `C`
  without odd cycles and `V₁`, `V₂` its vertices of `M`-degree one and two (`strict_book_cover_le`).
  * If a vertex `z` of `C` lies on no edge of `M`, the triangle `uvz` extends the packing of the
    book to size at least `|M| + 1` (`card_le_of_uncovered`, `nu_book_ge_of_uncovered`), while the
    Book Lemma chain bounds the cover size by `2 * |M|`. Thus for any upper bound `k` on the size
    of a triangle packing, `|M| + 1 ≤ k` and the cover has size at most `2 * |M| ≤ 2 * k - 2 ≤ 2 * k - 1`.
  * Otherwise every core vertex lies on `M` (`strict_cover_no_isolated`). If `|V₁| ≥ 4`: the hub
    edge (`E0 = {uv}`), both spokes at every vertex of `V₂` (`Su = Sv = V₂`), and the core edges
    with both ends in `V₁`, which form a matching with `2 * |F| ≤ |V₁|` (`cover_and_matching`; the
    argument of the Book Inequality). If `|V₁| = 0` (the degree-two branch): the two spoke sets
    differ and the hub edge is omitted (`E0 = ∅`), taking all `u`-spokes (`Su = V`), all `v`-spokes
    except at the endpoints of one edge `xy` of `M` (`Sv = V ∖ {x, y}`), and the core edge `xy`;
    the `u`-spokes at every core vertex already hit every triangle containing both hubs. If
    `|V₁| = 2`, say `V₁ = {a, b}` (`cover_two_endpoints`): without the edge `ab`, the hub edge and
    both spokes at `V₂` (`cover_a`); with `ab` and `a` on an edge `ap` of `M`, `p` of `M`-degree
    two, the hub edge, both spokes at `V₂ ∖ {p}`, and the edges `ab`, `ap`, since `bp` is not an
    edge of the triangle-free core (`cover_b`); if the edge of `M` at `a` is `ab` itself and `a`
    has a neighbour `w` of `M`-degree two, swap an edge at `w` for `aw`, which keeps `M` maximum
    (`even2_swap'`, `swap_case`) and returns to one of the two previous cases; and if `a` and `b`
    are adjacent only to each other, apply the Book Inequality to `C` without the edge `ab` and add
    that edge. In every case of this branch (where `M` meets every core vertex), the constructed
    cover has at most `2 * |M| - 1` edges.
  Combining the two branches — cover size at most `2 * |M| - 1` with packing size at least `|M|`
  when `M` meets every core vertex, and cover size at most `2 * |M|` with packing size at least
  `|M| + 1` when a vertex lies off `M` — yields the common triangle cover bound `2 * k - 1` for
  any upper bound `k` on the size of a triangle packing (`strict_book_cover_le`), whence
  `tau (book C) ≤ 2 * nu (book C) - 1` (`strict_book_lemma_thm`) and the upstream-shape statement
  (`strict_book_erdos_167_thm`).
* **Equality (`StrictBook.lean`, `book_equality_iff_thm`).** If `C` has more than two vertices the
  strict lemma applies and `nu (book C) ≥ 1` (`nu_book_pos`). If `C` has two vertices and an edge it
  is complete (`complete_of_card_two`), and so is its book: two triangles of a complete graph on
  four vertices share two vertices (`inter_card_two_of_complete`), so `nu = 1`
  (`nu_le_one_of_complete_four`), and no set of at most one edge meets all triangles
  (`two_le_card_of_cover_complete_four`), so `tau ≥ 2` (`two_le_tau_of_complete_four`, with the
  minimum in `tau` attained, `tau_spec`); `tau = 2` by the Book Lemma.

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
* The **Strict Book Lemma** was written as a proof sketch in the second-round note of
  24 December 2026 (GLM 5.4) and formalized in the third round; its equality case and the
  **Two-Hub Theorem** are from the third round (GLM 5.4), which also wrote the Lean proofs of
  `TwoHub.lean` and `StrictBook.lean`.
* For a hub pair `u`, `v` that is **not adjacent**, `{u, v}` is an independent set of two vertices
  meeting every triangle. That case of `two_hub` is due to earlier work. Tuza's inequality for every
  graph with an independent set of at most four vertices meeting every triangle is Corollary 1.2 of
  **Vamshi Jandhyala**, *Tuza's conjecture for graphs with an independent set meeting every
  triangle*, Hexagon preprint `hexagon:2612.03499v1` (17 December 2026), which also gives a Lean 4
  formalisation of its Theorem 1.1 and Corollary 1.2; when all spokes from `u` and `v` are present,
  `G` is the join of `I₂` with the triangle-free graph `G − {u, v}`, a case of Theorem 1.9 of
  **Gregory J. Puleo**, *Maximal k-edge-colorable subgraphs, Vizing's theorem, and Tuza's
  conjecture*, Discrete Math. **340** (2017), 1573–1580. The Lean proof `two_hub_thm` is
  independent of both: no text of this repository is taken from them, the proof uses a largest pair
  of matchings off the two vertices and an exchange argument, not the list-edge-colouring argument
  of the preprint or the edge-colouring argument of Puleo, and it does not distinguish adjacent from
  non-adjacent vertices, so it also covers the adjacent case, which the hypotheses of both exclude.
  Their formalisations are neither imported nor checked here.
* The notion of a 2-matching without odd cycles, the packing formula for the triangles meeting two
  hubs (Lemma 6.2), and a finite template inequality are in Gupta's preprint (§6). Its Lemma 6.3
  reduces the reducibility of the pair `{u, v}` in a 7-regular graph, for an edge `uv` of triangle
  codegree 6 respectively 5, to the following inequality on the core `H`, to be had for some set
  `R` of edges of `H`: `t + |R| + 2 q(R) ≤ 2 p(R)` with `t = 1`, respectively `t = 3`, where `q(R)`
  is the vertex cover number of `H − R` and `p(R)` the largest number of pairwise edge-disjoint
  triangles `uvx`, `uxy`, `vxy` with `xy ∈ R`. Proposition 7.1 verifies it by computer for every
  graph `H` on six vertices other than `K₆` (`t = 1`). Proposition 8.1 (`t = 3`) finds that exactly
  32 of the 1,024 labelled graphs on five vertices admit no such `R`; they form five isomorphism
  classes, `K̄₅` (edgeless), `K_{1,4}`, `K₃ ⊔ K₂`, the bowtie `K₁ ∨ 2K₂` and `K₅`. The Book
  Inequality does not prove Gupta's template inequality (even at `t = 1` and `R = F`), and gives
  no case with `t = 3`. Rather, it is a related inequality with a different packing parameter:
  uniformly for every finite simple graph `G` with an edge and a minimum-cost 2-cover `(S, F)`,
  it proves `1 + |F| + 2 q(F) ≤ 1 + f(G) ≤ 2 beta(G)`, where `beta(G)` maximizes over all core
  edges of `G`, whereas Gupta's `p(R)` restricts which core edges can contribute packing triangles
  to edges in `R`. The two inequalities are distinct: for example, on a three-edge star `K_{1,3}`,
  a minimum 2-cover can take `S` to be the center vertex and `F = ∅`, making Gupta's left-hand
  side `1 + 0 + 2 · 1 = 3` while the packing restricted to `F = ∅` has at most one triangle
  through both hubs (`2 p(∅) ≤ 2`), whereas `beta(K_{1,3}) = 2` gives `2 beta(K_{1,3}) = 4`. Books over triangle-free cores with at most six vertices are covered by Proposition 7.1
  as well as by the Book Lemma, which has no bound on the size of the core. No text of this
  repository is taken from the preprint.
* The upstream-shape theorems, the `K₄` sharpness example and the Lean 4 formalization are new to
  the versions in which they first appear. `K₄` as the example showing the constant `2` is sharp is
  classical and is formalized upstream as `erdos_167.variants.K4`; `K4_sharp` is an independent
  proof and does not import it.

## What is not claimed

`erdos_167` (Tuza's conjecture) and its `K₅`-free case (Gupta, Question 12.4) remain open. The
theorems of this repository concern books and graphs with two vertices meeting every triangle:

* The Book Lemma is a statement about one book. A general `K₅`-free graph does not decompose into
  edge-disjoint books; for an edge `uv` of a `K₅`-free graph the common neighbourhood
  `N(u) ∩ N(v)` induces a triangle-free graph `C`, and `B(C)` is the induced subgraph on
  `{u, v} ∪ (N(u) ∩ N(v))`, but triangles of `G` sharing an edge with a triangle of this `B(C)`
  need not lie inside it.
* The Two-Hub Theorem is a statement about graphs with a hub pair. Nothing is claimed for graphs
  without one, and no decomposition of a `K₅`-free graph into hub-pair graphs or books is claimed.
* The finite checks of the companion research packet (all triangle-free cores with at most 7
  vertices; all graphs with a hub pair and a triangle with at most 7 vertices) are evidence for
  the statements before the formalization, not part of the verified results, and are not in this
  repository.
* The independent checks of both versions were made by AI models of a family other than the one
  that wrote the Lean code, as text and evidence reviews; they are not Lean proofs. No human expert
  has reviewed the Lean source of either version.
* That the results are new beyond the overlaps listed under **Provenance** (Gupta's finite check,
  Aparna Lakshmanan–Bujtás–Tuza, Puleo, Jandhyala) is not established: the search was not a full
  literature search.

## Prior work

Prior-work search on **24 and 25 December 2026**. The bibliographic data and registry records
below were checked on **25 December 2026** against Crossref, arXiv, DataCite, Zenodo, preprint-server
pages, GitHub and the Palomar Registry (listed neutrally; no correctness claim is made about
third-party preprints, and none of these repositories was checked by us):

* **Zsolt Tuza**, *Conjecture*, in *Finite and Infinite Sets* (Eger, 1981), Colloq. Math. Soc.
  János Bolyai **37**, North-Holland, 1984, p. 888: poses the conjecture. The full paper is **Z.
  Tuza**, *A conjecture on triangles of graphs*, Graphs and Combinatorics **6** (1990), 373–380,
  [doi:10.1007/BF01787705](https://doi.org/10.1007/BF01787705). The problem page lists the problem
  under P. Erdős, *Problems and results in combinatorial analysis and graph theory*, Discrete Math.
  **72** (1988), 81–92, [doi:10.1016/0012-365X(88)90196-3](https://doi.org/10.1016/0012-365X(88)90196-3).
* **P. E. Haxell**, *Packing and covering triangles in graphs*, Discrete Math. **195** (1999),
  251–254 (factor `66/23`); **Lixing Yi** ([arXiv:2608.23010](https://arxiv.org/abs/2608.23010),
  `63/22`); **Sichen Wang** ([arXiv:2609.13831](https://arxiv.org/abs/2609.13831), `165/59`,
  formalized in Lean 4 in [`sichen-wang/tuza-lean`](https://github.com/sichen-wang/tuza-lean));
  **Nguyen Minh Vuong** ([arXiv:2612.12882](https://arxiv.org/abs/2612.12882), `8/3`): universal
  bounds. The registry records the universal bound `81/29` as `PALOMAR-2026-11-22-000018` and
  Haxell's bound as `PALOMAR-2026-12-18-000175`.
* **Gregory J. Puleo**, *Maximal k-edge-colorable subgraphs, Vizing's theorem, and Tuza's
  conjecture*, Discrete Math. **340** (2017), 1573–1580,
  [doi:10.1016/j.disc.2017.02.020](https://doi.org/10.1016/j.disc.2017.02.020)
  ([arXiv:1510.07017](https://arxiv.org/abs/1510.07017)), Theorem 1.9: Tuza's inequality for every
  join `Iₖ ∨ H` of an independent set with a triangle-free graph. A book whose hubs are not
  adjacent is such a join with `k = 2`; see **Provenance**.
* **G. Chapuy, M. DeVos, J. McDonald, B. Mohar and D. Scheide**, *Packing triangles in weighted
  graphs*, SIAM J. Discrete Math. **28**(1) (2014), 226–239: an edge-weighted version of the
  conjecture, with improved bounds in terms of the fractional packing number.
* **J. Kahn and J. Park**, *Tuza's conjecture for random graphs*, Random Structures Algorithms
  **61**(2) (2022), 235–249: the conjecture for random graphs.
* **Vamshi Jandhyala**, *Tuza's conjecture for graphs with an independent set meeting every
  triangle*, Hexagon preprint
  [`hexagon:2612.03499v1`](https://hexagonmath.org/2612.03499v1), 17 December 2026 (17 pages;
  the same text is deposited as [doi:10.5281/zenodo.25158026](https://doi.org/10.5281/zenodo.25158026)):
  the conjecture for every graph with an independent set of at most four vertices meeting every
  triangle, with a Lean 4 formalisation of its Theorem 1.1 and Corollary 1.2 in
  [`jvvk/mathematics`](https://github.com/jvvk/mathematics/tree/tuza-independent-transversal-v2/tuza-independent-transversal)
  (tag `tuza-independent-transversal-v2`). Its page marks the text as primarily AI-generated and as
  not checked by any human. See **Provenance** for the overlap with `two_hub`.
* **A. Gupta**, [arXiv:2608.06538](https://arxiv.org/abs/2608.06538) (maximum degree at most 7). Its
  Question 12.4 asks whether every `K₅`-free graph satisfies `τ ≤ 2 ν` and records that the core of an
  edge in a `K₅`-free graph is triangle-free. Its §6 defines the same 2-matchings without odd cycles,
  proves the packing formula for the triangles meeting two hubs (Lemma 6.2), and reduces the reducibility
  of an edge of triangle codegree 6, respectively 5, to the template inequality `t + |R| + 2 q(R) ≤ 2 p(R)`
  with `t = 1`, respectively `t = 3` (Lemma 6.3). Proposition 7.1 verifies that inequality by computer
  for every graph on six vertices other than `K₆`; Proposition 8.1, for five vertices and `t = 3`, finds
  exactly 32 of the 1,024 labelled graphs with no such `R`, in five isomorphism classes. The Book
  Inequality is a related inequality for every graph with an edge that uses a different packing
  parameter (`beta(G)` over all core edges rather than Gupta's `p(R)` restricted to edges in `R`),
  and does not prove Gupta's template inequality at `t = 1, R = F` or for general `t, R`
  (**Provenance**).
  **Kandasamy** ([arXiv:2610.15269](https://arxiv.org/abs/2610.15269), maximum degree at most 10).
* **S. Aparna Lakshmanan, Csilla Bujtás and Zsolt Tuza**, *Small edge sets meeting all triangles of
  a graph*, Graphs and Combinatorics **28**(3) (2012), 381–392,
  [doi:10.1007/s00373-011-1048-8](https://doi.org/10.1007/s00373-011-1048-8) (4-colourable graphs);
  **G. Puleo**, *Tuza's conjecture for graphs with maximum average degree less than 7*, European J.
  Combin. **49** (2015), 134–152,
  [doi:10.1016/j.ejc.2015.03.006](https://doi.org/10.1016/j.ejc.2015.03.006)
  ([arXiv:1308.2211](https://arxiv.org/abs/1308.2211));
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

No Lean 4 formalization of Tuza's inequality for books over arbitrary triangle-free cores, of its
strict form, or for graphs in which two adjacent vertices meet every triangle, with spokes possibly
missing, was found on 24 and
25 December 2026 in erdosproblems.com, erdosproblems.ai, erdosproblemaday.com, the
formal-conjectures issues and pull requests, the Palomar Registry, GitHub and arXiv (first pass at
16:09 UTC on 24 December, recheck of the same sources at 21:52 UTC, and a further search on
25 December, which found the preprint of Jandhyala for the independent case). This was not a full
literature search, so novelty beyond these sources is not established.

## How to verify

Requires [elan](https://github.com/leanprover/elan) (toolchain `leanprover/lean4:v4.37.0`,
Mathlib `v4.37.0` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) and Python 3:

```sh
./verify.sh
```

`verify.sh` fetches the prebuilt Mathlib cache when it is missing, exports `LEAN_NUM_THREADS=1`,
and runs:

1. `python3 -I -B scripts/check_statements.py` — `Challenge.lean` copies the upstream proposition,
   the two upstream definitions and the sixteen project definitions word for word from the project
   files, and the nine statements are identical in `Challenge.lean`, `Solution.lean` and the backing
   `*_thm` theorems (with seven negative controls).
2. `lake env lean Challenge.lean` — exactly nine `declaration uses 'sorry'` warnings and no other
   diagnostic.
3. `lake build Pinned BookCore BookInequality Book Sharp TwoHub StrictBook` and `lake build Solution`.
4. `python3 scripts/lean_gate.py` — source scan, build, pinned-package check, `leanchecker`
   kernel replay of the seven proof modules and `Solution` (eight modules), and the out-of-band
   axiom audit of the eighteen theorems.

It ends with `RESULT: PASS`. For registry comparison, `comparator.json` names the nine public
theorems (`lake comparator --config comparator.json`). On 25 December 2026, on a fresh build, all
of the following passed on this tree: `verify.sh` (`RESULT: PASS`), `lake comparator` ("Your
solution is okay!"), and a second-kernel dry run (Lean export of both modules with the compared
theorems: `con-ron --verified` accepts every declaration of the `Solution` export and declines the
`Challenge` export for its use of `sorryAx`; `nanoda` accepts the `Solution` export under strict
axioms and rejects the `Challenge` export).

GitHub Actions CI (`.github/workflows/verify.yml`) runs `bash verify.sh` on every push, tag and
pull request. `.github/workflows/palomar-preflight.yml` runs the registry's mechanical preflight.

## AI involvement

- **Proof of the Book Inequality:** Gemini Neon (High), in an independent blind review of the
  first-round packet (24 December 2026); the same review falsified the first round's max-cut lemma.
- **Cover and packing witnesses; bipartite-core book lemma:** GLM 5.4 (first round).
- **Strict Book Lemma (proof sketch), Two-Hub Theorem, equality case; Lean 4 formalization of
  `TwoHub.lean` and `StrictBook.lean`; extension of `Challenge.lean` / `Solution.lean`,
  `comparator.json` and the verification scripts; this version of this file and of
  `formalization.yaml`:** GLM 5.4 (version 0.2.0). Checked by the mechanical gate, the textual
  identity check in `verify.sh`, `lake comparator` and the two second kernels, and reviewed on
  25 December 2026 by another model family (next item); no human has reviewed this version.
- **Lean 4 formalization of `BookCore.lean`, `BookInequality.lean`, `Book.lean`, `Sharp.lean`,
  `Challenge.lean` / `Solution.lean`, `comparator.json`, packaging (version 0.1.0):** GLM 5.4.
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
  stale disclaimers); they are corrected, and the checks of version 0.2.0 (next item) read the
  corrected metadata again. Neither check covered the correctness of the third-party work cited
  under **Prior work**.
- **Independent checks of version 0.2.0 (25 December 2026, Gemini Neon (High), the model family
  that made the checks of version 0.1.0 and not the one that wrote the Lean code; no author
  verdict was shared):** a proof-blind statement check, which read `Challenge.lean`,
  `Pinned.lean`, `comparator.json` and the metadata but no proof file, confirmed that the three
  upstream declarations still match the pinned upstream files word for word, audited the sixteen
  project definitions, found none of the nine theorems vacuous, truncated or dependent on an edge
  case, and returned `MATCH / NON-VACUOUS (9/9)`; it is a text comparison, not a Lean proof. A
  blind adversarial review read `TwoHub.lean` and `StrictBook.lean` line by line, confirmed that
  the Lean files of version 0.1.0 are byte-identical to that version, re-executed the
  exact-arithmetic verifier of the companion research packet read-only and reproduced its digests,
  and checked the kernel, comparator and second-kernel logs against the exported tree: no
  objection to the mathematics, the Lean proofs, the Gate-0 packet or the kernel checks. Both
  found that this file and `formalization.yaml` overstated the relation of the Book Inequality to
  Gupta's template inequality and the novelty of the results, together with a miscount, citation
  errors and stale review statements; these are corrected in this version, and the corrected text
  has not been reviewed again. Neither check covered the correctness of the third-party work cited
  under **Prior work**.
- **Version 0.2.1 docstring, README and metadata revisions (25 December 2026, Gemini Neon (High)):**
  addressed both requested changes and all seven comments from the Palomar editorial review of
  version 0.2.0 (`TwoHub.lean`, `StrictBook.lean`, `Sharp.lean` docstrings only, plus `README.md`,
  `formalization.yaml`, `CITATION.cff` and `.github/workflows/palomar-preflight.yml`), with zero
  changes to any Lean theorem statement, definition or proof term. The revised prose has not been
  reviewed again.
- **Human review and publication:** pending. No human expert has reviewed the Lean source.

## Citation

See [`CITATION.cff`](CITATION.cff).

## License

Original code and Lean 4 proofs in this repository are licensed under the
[Apache License, Version 2.0](LICENSE) (`Copyright 2026 Nicolas Fernando Martini`).
`Pinned.lean` contains verbatim definitions from `google-deepmind/formal-conjectures` licensed
under the Apache License, Version 2.0; see [`NOTICE`](NOTICE) for full attribution.
