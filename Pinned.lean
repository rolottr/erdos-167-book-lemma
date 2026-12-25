module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Pinned upstream statements

Copied word for word from google-deepmind/formal-conjectures at commit
`92123779a5974d3bdd8e5b662b8e9f1fad8d816c`:

* `SimpleGraph.IsTrianglePacking` and `SimpleGraph.CanBeMadeTriangleFree`, from
  `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`
  (file SHA-256 `fb8ad946714cd35fc818cbec09acca93eb3592147c5857c284985f6220e9902c`);
* the statement of `erdos_167`, from `FormalConjectures/ErdosProblems/167.lean`
  (file SHA-256 `d97b01624f6f3ac0d9e832044fad0c7a306717fb2f0776af910ca75a91d4c1f3`), bound as a
  proposition.

The open statement `erdos_167` is not claimed. This repository does not import formal-conjectures.
-/

@[expose] public section

namespace SimpleGraph

/-- `T` is a family of edge-disjoint triangles in `G`: every member is a triangle of `G`, and
two distinct members share at most one vertex. -/
def IsTrianglePacking [DecidableEq V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset V)).Pairwise (fun s t ↦ (s ∩ t).card ≤ 1)

/-- `G` can be made triangle-free by deleting at most `m` of its edges. -/
def CanBeMadeTriangleFree (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ S.card ≤ m ∧
    (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

end SimpleGraph

@[expose] public section

namespace Erdos167

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The statement of `Erdos167.erdos_167` as a proposition, copied word for word.  It is open and
is **not** claimed here. -/
def erdos_167 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
      (∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k)

end Erdos167

end
