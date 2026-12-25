module

public import Book

/-!
# Sharpness: the book over a single edge is `K₄`

For the core `C = ⊤` on two vertices (a single edge) the book `book C` is `K₄`, with
`tau = 2` and `nu = 1`.  Hence the constant `2` in the Book Lemma cannot be improved, and
the upstream statement `CanBeMadeTriangleFree G (2 * k)` is tight already for `k = 1`.

For `tau = 2`, `decide` checks in the kernel that at most one edge cannot cover all triangles
(`K4book_not_one_edge`) and that the hub edge together with the core edge does cover them
(`K4book_cover_two`).  For `nu = 1`, the packing upper bound (`K4book_packing_le_one`) does not
use `decide`: it uses the cardinalities of the intersection and union of two three-element sets
on four vertices, while a singleton packing (`K4book_singleton_packing`) supplies the lower bound.
-/

@[expose] public section

namespace Book167

open SimpleGraph Relation Sum

/-! ## `edgeFinset` and `Fintype` instances -/

/-- `G.edgeFinset` does not depend on the `Fintype G.edgeSet` instance. -/
theorem edgeFinset_congr {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (i j : Fintype G.edgeSet) :
    @SimpleGraph.edgeFinset V G i = @SimpleGraph.edgeFinset V G j := by
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

/-- Transfer a subset statement about `G.edgeFinset` across `Fintype` instances. -/
theorem subset_edgeFinset_congr {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (i j : Fintype G.edgeSet) {s : Finset (Sym2 V)}
    (h : s ⊆ @SimpleGraph.edgeFinset V G i) : s ⊆ @SimpleGraph.edgeFinset V G j :=
  h.trans (Finset.subset_of_eq (edgeFinset_congr G i j))

/-- `EdgeIn e t` iff both endpoints of `e` lie in `t`. -/
theorem edgeIn_iff_toFinset_subset {V : Type*} [DecidableEq V] {e : Sym2 V} {t : Finset V} :
    EdgeIn e t ↔ e.toFinset ⊆ t := by
  constructor
  · intro h _v hv
    exact h _ (Sym2.mem_toFinset.mp hv)
  · intro h _v hv
    exact h (Sym2.mem_toFinset.mpr hv)

/-- The empty family is a triangle packing. -/
theorem isTrianglePacking_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    G.IsTrianglePacking ∅ :=
  ⟨fun t ht => absurd ht (Finset.notMem_empty t),
    fun s hs _ _ _ => absurd hs (Finset.notMem_empty s)⟩

/-- Any bound on the size of every triangle packing of `G` bounds `nu G`. -/
theorem nu_le_of_forall {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (h : ∀ T, G.IsTrianglePacking T → T.card ≤ n) : nu G ≤ n := by
  have hmem : nu G ∈ {n | ∃ T, G.IsTrianglePacking T ∧ T.card = n} :=
    Nat.sSup_mem ⟨0, ⟨∅, isTrianglePacking_empty G, by simp⟩⟩
      ⟨n, fun a ha => by obtain ⟨T, hT, rfl⟩ := ha; exact h T hT⟩
  obtain ⟨T, hT, hTc⟩ := hmem
  rw [← hTc]
  exact h T hT

/-! ## The book over a single edge -/

/-- The book over a single edge, on the vertex type `Fin 2 ⊕ Bool`. -/
abbrev K4book : SimpleGraph (Fin 2 ⊕ Bool) := book (⊤ : SimpleGraph (Fin 2))

/-- Decidability of adjacency in `K4book`, given concretely so that the finite checks below can be
evaluated by the kernel. -/
instance : DecidableRel K4book.Adj := fun x y => by
  cases x <;> cases y <;>
    simp only [K4book, book, bookAdj, SimpleGraph.top_adj] <;>
    first
      | exact isTrue trivial
      | infer_instance

set_option maxRecDepth 8000 in
/-- No single edge meets every triangle of `K4book` (a finite check: 4 vertices, 6 edges). -/
theorem K4book_not_one_edge : ∀ X : Finset (Sym2 (Fin 2 ⊕ Bool)),
    (X ⊆ K4book.edgeFinset ∧ ∀ t : Finset (Fin 2 ⊕ Bool), t.card = 3 ∧
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → K4book.Adj x y) → ∃ e ∈ X, e.toFinset ⊆ t) → ¬ X.card ≤ 1 := by
  decide

/-- Two triangles of `K4book` share two vertices, so a packing has at most one member. -/
theorem K4book_packing_le_one : ∀ T : Finset (Finset (Fin 2 ⊕ Bool)),
    K4book.IsTrianglePacking T → T.card ≤ 1 := by
  intro T hT
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  have hp := hT.2 (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
  have hca := (hT.1 a ha).card_eq
  have hcb := (hT.1 b hb).card_eq
  have hcard := Finset.card_le_card (Finset.subset_univ (a ∪ b) : (a ∪ b) ⊆ Finset.univ)
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hcard
  have hi := Finset.card_inter_add_card_union a b
  omega

set_option maxRecDepth 8000 in
/-- The hub edge together with the core edge meets every triangle of `K4book` (a finite check). -/
theorem K4book_cover_two :
    (({s(inr false, inr true), s(inl 0, inl 1)} : Finset (Sym2 (Fin 2 ⊕ Bool))) ⊆
        K4book.edgeFinset ∧
      ∀ t : Finset (Fin 2 ⊕ Bool), t.card = 3 ∧
        (∀ x ∈ t, ∀ y ∈ t, x ≠ y → K4book.Adj x y) →
        ∃ e ∈ ({s(inr false, inr true), s(inl 0, inl 1)} : Finset (Sym2 (Fin 2 ⊕ Bool))),
          e.toFinset ⊆ t) := by
  decide

/-- The hub edge and the core edge form a triangle cover of `K4book` of size two. -/
theorem K4book_isTriangleCover :
    IsTriangleCover K4book
      ({s(inr false, inr true), s(inl 0, inl 1)} : Finset (Sym2 (Fin 2 ⊕ Bool))) := by
  refine ⟨subset_edgeFinset_congr K4book _ _ K4book_cover_two.1, fun t ht => ?_⟩
  obtain ⟨e, he, hE⟩ := K4book_cover_two.2 t ht
  exact ⟨e, he, edgeIn_iff_toFinset_subset.mpr hE⟩

/-- The covering number of `K4book` is two. -/
theorem K4book_tau : tau K4book = 2 := by
  refine le_antisymm (tau_le K4book_isTriangleCover) ?_
  by_contra hcon
  have hmem : tau K4book ∈ {n | ∃ X, IsTriangleCover K4book X ∧ X.card = n} :=
    Nat.sInf_mem ⟨2, ⟨_, K4book_isTriangleCover, by decide⟩⟩
  obtain ⟨X, hX, hXc⟩ := hmem
  have hc : X.card ≤ 1 := by omega
  refine K4book_not_one_edge X ⟨subset_edgeFinset_congr K4book _ _ hX.1, fun t ht => ?_⟩ hc
  obtain ⟨e, he, hE⟩ := hX.2 t ht
  exact ⟨e, he, edgeIn_iff_toFinset_subset.mp hE⟩

/-- `{hub, a, b}` is a triangle of `K4book`. -/
theorem K4book_triangle :
    K4book.IsNClique 3 ({inr false, inl 0, inl 1} : Finset (Fin 2 ⊕ Bool)) :=
  ⟨fun x hx y hy hxy => by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · trivial
    · trivial
    · trivial
    · exact absurd rfl hxy
    · trivial
    · trivial
    · trivial
    · exact absurd rfl hxy, by decide⟩

/-- The singleton family `{triangle}` is a triangle packing of `K4book`. -/
theorem K4book_singleton_packing :
    K4book.IsTrianglePacking ({ {inr false, inl 0, inl 1} } : Finset (Finset (Fin 2 ⊕ Bool))) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp ht]
    exact K4book_triangle
  · intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_singleton] at hs ht
    exact absurd (hs.trans ht.symm) hst

/-- The packing number of `K4book` is one. -/
theorem K4book_nu : nu K4book = 1 := by
  refine le_antisymm ?_ ?_
  · refine nu_le_of_forall fun T hT => ?_
    exact K4book_packing_le_one T hT
  · simpa using le_nu K4book_singleton_packing

-- The context of the compared theorem: the same `open`, `universe` and `variable` commands as in
-- `Challenge.lean` and `Solution.lean`.  It is declared here, after the finite checks above, which
-- need the computable instances and therefore no `open Classical`.
open Classical SimpleGraph Relation Sum

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Sharpness.**  `tau (book over a single edge) = 2` and `nu = 1`. -/
theorem K4_sharp_thm : tau K4book = 2 ∧ nu K4book = 1 := ⟨K4book_tau, K4book_nu⟩

/-- The constant `2` in the Book Lemma is attained by the book over a single edge. -/
theorem K4_tight_thm : tau K4book = 2 * nu K4book := by
  rw [K4book_tau, K4book_nu]

end Book167

end
