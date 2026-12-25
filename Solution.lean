module

public import Book
public import Sharp

/-!
# Solution: Erdős Problem #167 — Tuza's inequality for books over triangle-free cores

Proves the four theorems stated in `Challenge.lean`. Each proof applies a backing theorem of the
project to its arguments: `book_inequality_thm` (`BookInequality.lean`), `book_lemma_thm` and
`book_erdos_167_thm` (`Book.lean`), and `K4_sharp_thm` (`Sharp.lean`), over the definitions of
`Pinned.lean`, `BookCore.lean`, `Book.lean` and `Sharp.lean`. The statements are the same as in
`Challenge.lean`, and the definitions they mention are those of the files whose text
`Challenge.lean` copies. There is no `sorry`, `admit` or `native_decide` in this file or in
anything it imports, and the four theorems depend only on `propext`, `Classical.choice` and
`Quot.sound` (`scripts/lean_gate.py` checks this out of band).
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

end Book167

end
