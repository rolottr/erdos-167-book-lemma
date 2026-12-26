module

public import Book
public import Sharp
public import TwoHub
public import ThreeHub
public import HubForest
public import CyclicHub
public import StrictBook

/-!
# Solution: Erdős Problem #167 — Tuza's inequality for books over triangle-free cores, for graphs with
two vertices meeting every triangle, for three such vertices, for hub sets that peel off one by one,
and for hub sets that peel off with the edges between the hubs free

Proves the twenty-eight theorems stated in `Challenge.lean`. Each proof applies a backing theorem of the
project to its arguments: `book_inequality_thm` (`BookInequality.lean`), `book_lemma_thm` and
`book_erdos_167_thm` (`Book.lean`), `K4_sharp_thm` (`Sharp.lean`), `strict_book_lemma_thm`,
`book_equality_iff_thm` and `strict_book_erdos_167_thm` (`StrictBook.lean`), `two_hub_thm` and
`two_hub_erdos_167_thm` (`TwoHub.lean`), and `three_hub_thm`, `three_hub_erdos_167_thm`,
`three_hub_k4_thm` and `K5_free_of_three_hubs_thm` (`ThreeHub.lean`), `leaf_peel_thm`,
`leaf_peel_erdos_167_thm`, `forest_hub_thm`, `forest_hub_erdos_167_thm` and
`K5_free_of_forest_hubs_thm` (`HubForest.lean`), and `hub_peel2_thm`, `hub_peel2_erdos_167_thm`,
`K5_free_of_hub_peel2_thm`, `cmn_forest_hub_thm`, `cmn_forest_hub_erdos_167_thm`, `no_cmn_hub_thm`,
`no_cmn_hub_erdos_167_thm`, `hub_tri_peel_thm`, `hub_tri_peel_erdos_167_thm` and
`K5_free_of_hub_tri_peel_thm` (`CyclicHub.lean`), over the definitions of `Pinned.lean`,
`BookCore.lean`, `Book.lean`, `Sharp.lean`, `TwoHub.lean`, `ThreeHub.lean`, `HubForest.lean` and
`CyclicHub.lean`. The statements are the same as in `Challenge.lean`, and the definitions they
mention are those of the files whose text `Challenge.lean` copies. There is no `sorry`, `admit` or
`native_decide` in this file or in anything it imports, and the twenty-eight theorems depend only on
`propext`, `Classical.choice` and `Quot.sound` (`scripts/lean_gate.py` checks this out of band).
-/

@[expose] public section

namespace Book167

open Classical SimpleGraph Relation Sum

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Proved from `book_inequality_thm` (`BookInequality.lean`); the statement is that of
`Challenge.lean`. -/
theorem book_inequality {G : SimpleGraph V} (hne : G.edgeFinset.Nonempty) : f G ≤ 2 * beta G - 1 :=
  book_inequality_thm hne

/-- Proved from `book_lemma_thm` (`Book.lean`); the statement is that of `Challenge.lean`. -/
theorem book_lemma (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty) :
    tau (book C) ≤ 2 * nu (book C) :=
  book_lemma_thm C hC hne

/-- Proved from `book_erdos_167_thm` (`Book.lean`); the statement is that of `Challenge.lean`. -/
theorem book_erdos_167 (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty)
    (k : ℕ) (hk : ∀ T, (book C).IsTrianglePacking T → T.card ≤ k) :
    (book C).CanBeMadeTriangleFree (2 * k) :=
  book_erdos_167_thm C hC hne k hk

/-- Proved from `K4_sharp_thm` (`Sharp.lean`); the statement is that of `Challenge.lean`. -/
theorem K4_sharp : tau K4book = 2 ∧ nu K4book = 1 :=
  K4_sharp_thm

/-- Proved from `strict_book_lemma_thm` (`StrictBook.lean`); the statement is that of
`Challenge.lean`. -/
theorem strict_book_lemma (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty)
    (hV : Fintype.card V ≠ 2) : tau (book C) ≤ 2 * nu (book C) - 1 :=
  strict_book_lemma_thm C hC hne hV

/-- Proved from `book_equality_iff_thm` (`StrictBook.lean`); the statement is that of
`Challenge.lean`. -/
theorem book_equality_iff (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty) :
    tau (book C) = 2 * nu (book C) ↔ Fintype.card V = 2 :=
  book_equality_iff_thm C hC hne

/-- Proved from `strict_book_erdos_167_thm` (`StrictBook.lean`); the statement is that of
`Challenge.lean`. -/
theorem strict_book_erdos_167 (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty)
    (hV : Fintype.card V ≠ 2) (k : ℕ) (hk : ∀ T, (book C).IsTrianglePacking T → T.card ≤ k) :
    (book C).CanBeMadeTriangleFree (2 * k - 1) :=
  strict_book_erdos_167_thm C hC hne hV k hk

/-- Proved from `two_hub_thm` (`TwoHub.lean`); the statement is that of `Challenge.lean`. -/
theorem two_hub {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hp : HubPair G u v) :
    tau G ≤ 2 * nu G :=
  two_hub_thm huv hp

/-- Proved from `two_hub_erdos_167_thm` (`TwoHub.lean`); the statement is that of `Challenge.lean`. -/
theorem two_hub_erdos_167 {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hp : HubPair G u v)
    (k : ℕ) (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) :
    G.CanBeMadeTriangleFree (2 * k) :=
  two_hub_erdos_167_thm huv hp k hk

/-- Proved from `three_hub_thm` (`ThreeHub.lean`); the statement is that of `Challenge.lean`. -/
theorem three_hub {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w) :
    tau G ≤ 2 * nu G :=
  three_hub_thm hp

/-- Proved from `three_hub_erdos_167_thm` (`ThreeHub.lean`); the statement is that of
`Challenge.lean`. -/
theorem three_hub_erdos_167 {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w)
    (k : ℕ) (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) :
    G.CanBeMadeTriangleFree (2 * k) :=
  three_hub_erdos_167_thm hp k hk

/-- Proved from `three_hub_k4_thm` (`ThreeHub.lean`); the statement is that of `Challenge.lean`. -/
theorem three_hub_k4 {G : SimpleGraph V} {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) (hmeets : ∀ t, IsTriangle G t → u ∈ t ∨ v ∈ t ∨ w ∈ t)
    (hv : ∀ K : Finset V, G.IsNClique 4 K → u ∈ K → v ∈ K → w ∈ K)
    (hw : ∀ K : Finset V, G.IsNClique 4 K → u ∈ K → w ∈ K → v ∈ K) :
    tau G ≤ 2 * nu G :=
  three_hub_k4_thm huv huw hvw hmeets hv hw

omit [Fintype V] in
/-- Proved from `K5_free_of_three_hubs_thm` (`ThreeHub.lean`); the statement is that of
`Challenge.lean`. -/
theorem K5_free_of_three_hubs {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w) :
    G.CliqueFree 5 :=
  K5_free_of_three_hubs_thm hp

/-- Proved from `leaf_peel_thm` (`HubForest.lean`); the statement is that of `Challenge.lean`. -/
theorem leaf_peel {G : SimpleGraph V} {w j r : V} (h : LeafPeel G w j r) : tau G ≤ 2 * nu G :=
  leaf_peel_thm h

/-- Proved from `leaf_peel_erdos_167_thm` (`HubForest.lean`); the statement is that of
`Challenge.lean`. -/
theorem leaf_peel_erdos_167 {G : SimpleGraph V} {w j r : V} (h : LeafPeel G w j r) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) :
    G.CanBeMadeTriangleFree (2 * k) :=
  leaf_peel_erdos_167_thm h k hk

/-- Proved from `forest_hub_thm` (`HubForest.lean`); the statement is that of `Challenge.lean`. -/
theorem forest_hub {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (hubGraph G S).IsAcyclic) :
    tau G ≤ 2 * nu G :=
  forest_hub_thm hS hmeets hacy

/-- Proved from `forest_hub_erdos_167_thm` (`HubForest.lean`); the statement is that of
`Challenge.lean`. -/
theorem forest_hub_erdos_167 {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (hubGraph G S).IsAcyclic) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) :
    G.CanBeMadeTriangleFree (2 * k) :=
  forest_hub_erdos_167_thm hS hmeets hacy k hk

omit [Fintype V] [DecidableEq V] in
/-- Proved from `K5_free_of_forest_hubs_thm` (`HubForest.lean`); the statement is that of
`Challenge.lean`. -/
theorem K5_free_of_forest_hubs {G : SimpleGraph V} {S : Finset V}
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (hubGraph G S).IsAcyclic) :
    G.CliqueFree 5 :=
  K5_free_of_forest_hubs_thm hmeets hacy

/-! ### The theorems of version 0.5.0 -/

/-- Proved from `hub_peel2_thm` (`CyclicHub.lean`); the statement is that of `Challenge.lean`. -/
theorem hub_peel2 {G : SimpleGraph V} {S : Finset V} (h : HubPeel2 G S) : tau G ≤ 2 * nu G :=
  hub_peel2_thm h

/-- Proved from `hub_peel2_erdos_167_thm` (`CyclicHub.lean`); the statement is that of
`Challenge.lean`. -/
theorem hub_peel2_erdos_167 {G : SimpleGraph V} {S : Finset V} (h : HubPeel2 G S) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) : G.CanBeMadeTriangleFree (2 * k) :=
  hub_peel2_erdos_167_thm h k hk

/-- Proved from `K5_free_of_hub_peel2_thm` (`CyclicHub.lean`); the statement is that of
`Challenge.lean`. -/
theorem K5_free_of_hub_peel2 {G : SimpleGraph V} {S : Finset V} (h : HubPeel2 G S) :
    G.CliqueFree 5 :=
  K5_free_of_hub_peel2_thm h

/-- Proved from `cmn_forest_hub_thm` (`CyclicHub.lean`); the statement is that of `Challenge.lean`. -/
theorem cmn_forest_hub {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (cmnGraphOn G S).IsAcyclic) :
    tau G ≤ 2 * nu G :=
  cmn_forest_hub_thm hS hmeets hacy

/-- Proved from `cmn_forest_hub_erdos_167_thm` (`CyclicHub.lean`); the statement is that of
`Challenge.lean`. -/
theorem cmn_forest_hub_erdos_167 {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (cmnGraphOn G S).IsAcyclic) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) : G.CanBeMadeTriangleFree (2 * k) :=
  cmn_forest_hub_erdos_167_thm hS hmeets hacy k hk

/-- Proved from `no_cmn_hub_thm` (`CyclicHub.lean`); the statement is that of `Challenge.lean`. -/
theorem no_cmn_hub {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t)
    (hno : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x, ¬ (G.Adj a x ∧ G.Adj b x)) : tau G ≤ 2 * nu G :=
  no_cmn_hub_thm hS hmeets hno

/-- Proved from `no_cmn_hub_erdos_167_thm` (`CyclicHub.lean`); the statement is that of
`Challenge.lean`. -/
theorem no_cmn_hub_erdos_167 {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t)
    (hno : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x, ¬ (G.Adj a x ∧ G.Adj b x)) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) : G.CanBeMadeTriangleFree (2 * k) :=
  no_cmn_hub_erdos_167_thm hS hmeets hno k hk

/-- Proved from `hub_tri_peel_thm` (`CyclicHub.lean`); the statement is that of `Challenge.lean`. -/
theorem hub_tri_peel {G : SimpleGraph V} {w j r : V} (h : HubTriPeel G w j r) :
    tau G ≤ 2 * nu G :=
  hub_tri_peel_thm h

/-- Proved from `hub_tri_peel_erdos_167_thm` (`CyclicHub.lean`); the statement is that of
`Challenge.lean`. -/
theorem hub_tri_peel_erdos_167 {G : SimpleGraph V} {w j r : V} (h : HubTriPeel G w j r) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) : G.CanBeMadeTriangleFree (2 * k) :=
  hub_tri_peel_erdos_167_thm h k hk

/-- Proved from `K5_free_of_hub_tri_peel_thm` (`CyclicHub.lean`); the statement is that of
`Challenge.lean`. -/
theorem K5_free_of_hub_tri_peel {G : SimpleGraph V} {w j r : V} (h : HubTriPeel G w j r) :
    G.CliqueFree 5 :=
  K5_free_of_hub_tri_peel_thm h

end Book167

end
