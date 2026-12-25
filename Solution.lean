module

public import Book
public import Sharp
public import TwoHub
public import StrictBook

/-!
# Solution: Erdős Problem #167 — Tuza's inequality for books over triangle-free cores and for graphs
with two vertices meeting every triangle

Proves the nine theorems stated in `Challenge.lean`. Each proof applies a backing theorem of the
project to its arguments: `book_inequality_thm` (`BookInequality.lean`), `book_lemma_thm` and
`book_erdos_167_thm` (`Book.lean`), `K4_sharp_thm` (`Sharp.lean`), `strict_book_lemma_thm`,
`book_equality_iff_thm` and `strict_book_erdos_167_thm` (`StrictBook.lean`), and `two_hub_thm` and
`two_hub_erdos_167_thm` (`TwoHub.lean`), over the definitions of `Pinned.lean`, `BookCore.lean`,
`Book.lean`, `Sharp.lean` and `TwoHub.lean`. The statements are the same as in `Challenge.lean`,
and the definitions they mention are those of the files whose text `Challenge.lean` copies. There
is no `sorry`, `admit` or `native_decide` in this file or in anything it imports, and the nine
theorems depend only on `propext`, `Classical.choice` and `Quot.sound` (`scripts/lean_gate.py`
checks this out of band).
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

end Book167

end
