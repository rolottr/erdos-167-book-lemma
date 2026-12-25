module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Challenge: Erdős Problem #167 — Tuza's inequality for books over triangle-free cores, for graphs with two vertices meeting every triangle, and for three such vertices one of which forms no diamond with either of the other two

[Erdős Problem #167](https://www.erdosproblems.com/167) asks whether every graph `G` with no
`k + 1` pairwise edge-disjoint triangles can be made triangle-free by deleting at most `2 * k`
edges (Tuza's conjecture). In Lean the statement is `Erdos167.erdos_167`, the proposition of
[`FormalConjectures/ErdosProblems/167.lean`](https://github.com/google-deepmind/formal-conjectures/blob/92123779a5974d3bdd8e5b662b8e9f1fad8d816c/FormalConjectures/ErdosProblems/167.lean)
of google-deepmind/formal-conjectures (commit `92123779a5974d3bdd8e5b662b8e9f1fad8d816c`, the commit
named in `Pinned.lean`), copied word for word. The conjecture is open and is **not** claimed here.

This file states thirteen results: seven about the *book* `book C` over a triangle-free graph `C`
(two adjacent hubs, both joined to every vertex of `C`, the core `C` supplying the remaining edges),
two about graphs in which two vertices meet every triangle, and four about graphs in which three
vertices meet every triangle and one of them forms no *diamond* with either of the other two
(`HubTriple`: no edge of the graph with both ends adjacent to that vertex and different from the
other two has both ends adjacent to one of them); each is left as a `sorry` here and proved in
`Solution.lean`. The definitions they mention are copied word for word from the project files
(`Pinned.lean`, `BookCore.lean`, `Book.lean`, `Sharp.lean`, `TwoHub.lean` and `ThreeHub.lean`), so
that this file depends on Mathlib only.

| Declaration | Meaning |
|---|---|
| `Book167.book_inequality` | **Book Inequality.** For every graph `G` with an edge, the minimum cost `f G` of a 2-cover of `G` is at most `2 * beta G - 1`, where `beta G` is the maximum size of a 2-matching of `G` whose edge set is the disjoint union of two matchings |
| `Book167.book_lemma` | **Book Lemma.** For every triangle-free `C` with an edge, the book over `C` satisfies Tuza's inequality `tau (book C) ≤ 2 * nu (book C)` |
| `Book167.book_erdos_167` | the same in the shape of the upstream statement: if every triangle packing of `book C` has at most `k` members, then `book C` can be made triangle-free by deleting at most `2 * k` edges |
| `Book167.K4_sharp` | **Sharpness.** The book over a single edge is `K₄`, with `tau = 2` and `nu = 1`; the constant `2` cannot be improved |
| `Book167.strict_book_lemma` | **Strict Book Lemma.** For every triangle-free `C` with an edge and more than two vertices, `tau (book C) ≤ 2 * nu (book C) - 1` |
| `Book167.book_equality_iff` | **Equality.** For every triangle-free `C` with an edge, `tau (book C) = 2 * nu (book C)` holds exactly when `C` has two vertices, in which case the book is `K₄` |
| `Book167.strict_book_erdos_167` | the Strict Book Lemma in the shape of the upstream statement: if every triangle packing of `book C` has at most `k` members, then `book C` can be made triangle-free by deleting at most `2 * k - 1` edges |
| `Book167.two_hub` | **Two-Hub Theorem.** For every graph `G` with two distinct vertices `u`, `v` that meet every triangle (`HubPair G u v`), `tau G ≤ 2 * nu G` |
| `Book167.two_hub_erdos_167` | the same in the shape of the upstream statement: if every triangle packing of such a `G` has at most `k` members, then `G` can be made triangle-free by deleting at most `2 * k` edges |
| `Book167.three_hub` | **Three-Hub Theorem.** For every graph `G` with three distinct vertices `u`, `v`, `w` that meet every triangle and such that no edge of `G` with both ends adjacent to `u` and different from `v` and `w` has both ends adjacent to `v`, or both ends adjacent to `w` (`HubTriple G u v w`; edges with an end in `{v, w}` are not subject to this condition), `tau G ≤ 2 * nu G` |
| `Book167.three_hub_erdos_167` | the same in the shape of the upstream statement: if every triangle packing of such a `G` has at most `k` members, then `G` can be made triangle-free by deleting at most `2 * k` edges |
| `Book167.three_hub_k4` | **Three-Hub Theorem in terms of 4-cliques.** If `u` is adjacent to `v` and to `w` (with `v ≠ w`; `v` and `w` themselves need not be adjacent), `u`, `v`, `w` meet every triangle, and no 4-clique of `G` contains `u` and `v` but not `w`, or `u` and `w` but not `v`, then `tau G ≤ 2 * nu G` |
| `Book167.K5_free_of_three_hubs` | every graph with three vertices as in `three_hub` is K₅-free |

The books, the graphs with two vertices meeting every triangle and the graphs with three such
vertices are instances of the problem, not the whole problem: `erdos_167` is not proved.
-/

@[expose] public section

namespace SimpleGraph

/-- Copied word for word from `Pinned.lean`. -/
def IsTrianglePacking [DecidableEq V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset V)).Pairwise (fun s t ↦ (s ∩ t).card ≤ 1)

/-- Copied word for word from `Pinned.lean`. -/
def CanBeMadeTriangleFree (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ S.card ≤ m ∧
    (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

end SimpleGraph

namespace Erdos167

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Copied word for word from `Pinned.lean`: the statement of `Erdos167.erdos_167` as a
proposition.  It is open and is **not** claimed here. -/
def erdos_167 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
      (∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k)

end Erdos167

/-! ## Definitions, copied word for word from the project files -/

namespace Book167

open Classical SimpleGraph Relation Sum

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Copied word for word from `BookCore.lean`. -/
def deg (M : Finset (Sym2 V)) (v : V) : ℕ := (M.filter (fun e => v ∈ e)).card

/-- Copied word for word from `BookCore.lean`. -/
structure Is2Matching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop where
  subset : M ⊆ G.edgeFinset
  deg_le_two : ∀ v : V, deg M v ≤ 2

/-- Copied word for word from `BookCore.lean`. -/
def IsMatchingEdges (P : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → ∀ v : V, v ∈ e → v ∉ e'

/-- Copied word for word from `BookCore.lean`. -/
def Even2Matching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  Is2Matching G M ∧ ∃ red blue : Finset (Sym2 V),
    IsMatchingEdges red ∧ IsMatchingEdges blue ∧ Disjoint red blue ∧ red ∪ blue = M

/-- Copied word for word from `BookCore.lean`. -/
structure Is2Cover (G : SimpleGraph V) (S : Finset V) (F : Finset (Sym2 V)) : Prop where
  sub : F ⊆ G.edgeFinset
  covers : ∀ e ∈ G.edgeFinset, (∃ v ∈ e, v ∈ S) ∨ e ∈ F

/-- Copied word for word from `BookCore.lean`. -/
noncomputable def beta (G : SimpleGraph V) : ℕ := sSup {n | ∃ M, Even2Matching G M ∧ M.card = n}

/-- Copied word for word from `BookCore.lean`. -/
noncomputable def f (G : SimpleGraph V) : ℕ := sInf {n | ∃ S F, Is2Cover G S F ∧ 2 * S.card + F.card = n}

/-- Copied word for word from `Book.lean`. -/
def IsTriangle (G : SimpleGraph V) (t : Finset V) : Prop :=
  t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y

/-- Copied word for word from `Book.lean`. -/
def EdgeIn (e : Sym2 V) (t : Finset V) : Prop := ∀ v ∈ e, v ∈ t

/-- Copied word for word from `Book.lean`. -/
def IsTriangleCover (G : SimpleGraph V) (X : Finset (Sym2 V)) : Prop :=
  X ⊆ G.edgeFinset ∧ ∀ t, IsTriangle G t → ∃ e ∈ X, EdgeIn e t

/-- Copied word for word from `Book.lean`. -/
noncomputable def tau (G : SimpleGraph V) : ℕ := sInf {n | ∃ X, IsTriangleCover G X ∧ X.card = n}

/-- Copied word for word from `Book.lean`. -/
noncomputable def nu (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ T : Finset (Finset V), G.IsTrianglePacking T ∧ T.card = n}

/-- Copied word for word from `Book.lean`. -/
def bookAdj (C : SimpleGraph V) : (V ⊕ Bool) → (V ⊕ Bool) → Prop
  | inl x, inl y => C.Adj x y
  | inl _, inr _ => True
  | inr _, inl _ => True
  | inr i, inr j => i ≠ j

/-- Copied word for word from `Book.lean`. -/
def book (C : SimpleGraph V) : SimpleGraph (V ⊕ Bool) where
  Adj := bookAdj C
  symm := ⟨fun a b h => by
    cases a <;> cases b <;> simp only [bookAdj] at h ⊢ <;>
      first
        | exact SimpleGraph.Adj.symm h
        | exact Ne.symm h⟩
  loopless := ⟨fun a h => by
    cases a <;> simp only [bookAdj] at h
    · exact C.ne_of_adj h rfl
    · exact h rfl⟩

/-- Copied word for word from `Sharp.lean`. -/
abbrev K4book : SimpleGraph (Fin 2 ⊕ Bool) := book (⊤ : SimpleGraph (Fin 2))

/-- Copied word for word from `TwoHub.lean`. -/
def HubPair (G : SimpleGraph V) (u v : V) : Prop := ∀ t, IsTriangle G t → u ∈ t ∨ v ∈ t

/-- Copied word for word from `ThreeHub.lean`. -/
structure HubTriple (G : SimpleGraph V) (u v w : V) : Prop where
  u_ne_v : u ≠ v
  u_ne_w : u ≠ w
  v_ne_w : v ≠ w
  meets : ∀ t, IsTriangle G t → u ∈ t ∨ v ∈ t ∨ w ∈ t
  no_diamond_v : ∀ ⦃x y : V⦄, G.Adj x y → G.Adj u x → G.Adj u y → x ≠ v → y ≠ v → x ≠ w → y ≠ w →
      ¬ (G.Adj v x ∧ G.Adj v y)
  no_diamond_w : ∀ ⦃x y : V⦄, G.Adj x y → G.Adj u x → G.Adj u y → x ≠ v → y ≠ v → x ≠ w → y ≠ w →
      ¬ (G.Adj w x ∧ G.Adj w y)

/-! ## The statements, copied word for word from the project files -/

/-- The statement of `book_inequality_thm` (`BookInequality.lean`), copied word for word. -/
theorem book_inequality {G : SimpleGraph V} (hne : G.edgeFinset.Nonempty) : f G ≤ 2 * beta G - 1 := by
  sorry

/-- The statement of `book_lemma_thm` (`Book.lean`), copied word for word. -/
theorem book_lemma (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty) :
    tau (book C) ≤ 2 * nu (book C) := by
  sorry

/-- The statement of `book_erdos_167_thm` (`Book.lean`), copied word for word. -/
theorem book_erdos_167 (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty)
    (k : ℕ) (hk : ∀ T, (book C).IsTrianglePacking T → T.card ≤ k) :
    (book C).CanBeMadeTriangleFree (2 * k) := by
  sorry

/-- The statement of `K4_sharp_thm` (`Sharp.lean`), copied word for word. -/
theorem K4_sharp : tau K4book = 2 ∧ nu K4book = 1 := by
  sorry

/-- The statement of `strict_book_lemma_thm` (`StrictBook.lean`), copied word for word. -/
theorem strict_book_lemma (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty)
    (hV : Fintype.card V ≠ 2) : tau (book C) ≤ 2 * nu (book C) - 1 := by
  sorry

/-- The statement of `book_equality_iff_thm` (`StrictBook.lean`), copied word for word. -/
theorem book_equality_iff (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty) :
    tau (book C) = 2 * nu (book C) ↔ Fintype.card V = 2 := by
  sorry

/-- The statement of `strict_book_erdos_167_thm` (`StrictBook.lean`), copied word for word. -/
theorem strict_book_erdos_167 (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty)
    (hV : Fintype.card V ≠ 2) (k : ℕ) (hk : ∀ T, (book C).IsTrianglePacking T → T.card ≤ k) :
    (book C).CanBeMadeTriangleFree (2 * k - 1) := by
  sorry

/-- The statement of `two_hub_thm` (`TwoHub.lean`), copied word for word. -/
theorem two_hub {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hp : HubPair G u v) :
    tau G ≤ 2 * nu G := by
  sorry

/-- The statement of `two_hub_erdos_167_thm` (`TwoHub.lean`), copied word for word. -/
theorem two_hub_erdos_167 {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hp : HubPair G u v)
    (k : ℕ) (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) :
    G.CanBeMadeTriangleFree (2 * k) := by
  sorry

/-- The statement of `three_hub_thm` (`ThreeHub.lean`), copied word for word. -/
theorem three_hub {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w) :
    tau G ≤ 2 * nu G := by
  sorry

/-- The statement of `three_hub_erdos_167_thm` (`ThreeHub.lean`), copied word for word. -/
theorem three_hub_erdos_167 {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w)
    (k : ℕ) (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) :
    G.CanBeMadeTriangleFree (2 * k) := by
  sorry

/-- The statement of `three_hub_k4_thm` (`ThreeHub.lean`), copied word for word. -/
theorem three_hub_k4 {G : SimpleGraph V} {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) (hmeets : ∀ t, IsTriangle G t → u ∈ t ∨ v ∈ t ∨ w ∈ t)
    (hv : ∀ K : Finset V, G.IsNClique 4 K → u ∈ K → v ∈ K → w ∈ K)
    (hw : ∀ K : Finset V, G.IsNClique 4 K → u ∈ K → w ∈ K → v ∈ K) :
    tau G ≤ 2 * nu G := by
  sorry

omit [Fintype V] in
/-- The statement of `K5_free_of_three_hubs_thm` (`ThreeHub.lean`), copied word for word. -/
theorem K5_free_of_three_hubs {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w) :
    G.CliqueFree 5 := by
  sorry

end Book167

end
