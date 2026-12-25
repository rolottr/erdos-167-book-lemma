module

public import Book

/-!
# Tuza's inequality for graphs in which two vertices meet every triangle

For every finite simple graph `G` with two vertices `u`, `v` that meet every triangle
(`HubPair G u v`: every triangle contains `u` or `v`), `tau G ≤ 2 * nu G`.

The proof does not use that `u` and `v` are adjacent, nor that any spoke exists.  Put
`A = N(u) ∖ {v}`, `B = N(v) ∖ {u}`, `H_A = G[E(A)]`, `H_B = G[E(B)]`.  The triangles of `G` are the
triangles `T_x = uvx` with `x ∈ A ∩ B` (present only when `uv` is an edge of `G`), the triangles
`{u} ∪ e` with `e ∈ H_A`, and the triangles `{v} ∪ e` with `e ∈ H_B`.  A *pair* is a matching
`Ra ⊆ H_A` together with a matching `Rb ⊆ H_B` that shares no edge with `Ra`.  The triangles
`{u} ∪ e`, `e ∈ Ra`, and `{v} ∪ e`, `e ∈ Rb`, are pairwise edge-disjoint, so `nu G` is at least the
size `|Ra| + |Rb|` of any pair.  Fix a pair of maximum size.

* The spokes at the vertices of `Ra` (at `u`) and of `Rb` (at `v`) meet every triangle whose edge
  lies in `H_A ∪ H_B` and touches the pair.  A triangle `{u} ∪ e` on an edge `e` of `H_A` that
  avoids `Ra` has its edge in `Rb` (`no_add_a`: otherwise `e` could be added to `Ra`), and then `e`
  lies on the front `F'` defined below and meets the triangle itself; likewise with `u` and `v`
  exchanged (`side_meets`, `no_add_b`).
* The *front* `F'` (`pairFront`) consists of the edges of the pair that lie in both `H_A` and `H_B`
  and whose vertices lie on no edge of the other matching.  For such an edge both of its triangles
  are met by the edge itself, and the spokes at its vertices are dropped: every other triangle
  `{u} ∪ xy` at one of its vertices `x` is met by the spoke at the other vertex `y` of the triangle.
  This is so because the pair admits no exchange (`pair_exchange`): if an edge `e₀` of `Ra` lies
  also on the `v`-side and its vertices lie on no edge of `Rb`, then there is no edge `f` of the
  `u`-side, outside `Rb` and different from `e₀`, whose vertices on `Ra` all lie on `e₀`; for then
  the original edge would move to the opposite matching (`Rb + e₀`) while its replacement `f`
  stays on the original side (`Ra - e₀ + f`), outside the opposite matching and meeting no other
  edge of the original matching, and the two would form a pair with one more edge than the maximum.
  So for such a triangle the edge `xy` is `e₀` itself, or `y` lies on `Ra` off the front and its
  spoke is kept (`front_helper`); the no-addition lemma `no_add_b` is what rules out a second
  front endpoint.
* A triangle `uvx` through a common neighbour `x ∈ A ∩ B` exists only when `uv` is an edge of `G`.
  Any such triangle is already met by a spoke unless `x` lies off both matchings `Ra` and `Rb` or
  on `F'`; in either case the cover includes the hub edge `uv`.  Increasing the packing size from
  `|Ra| + |Rb|` to `|Ra| + |Rb| + 1` via `uvx` (`isTrianglePacking_insert_T`) requires both that
  `uv` is an edge and that `x` lies off both `Ra` and `Rb`.

Each matching contributes two spokes per edge before the front `F'` is accounted for, so the cover
`hubCover` has at most `2 * (|Ra| + |Rb|) - |F'| + t'` edges (`hubCover_card_le`), where
`t' ∈ {0, 1}` indicates whether the cover includes the hub edge `uv` (namely `t' = 1` when `uv` is
an edge and either `F'` is nonempty or some common neighbour `x ∈ A ∩ B` lies off both `Ra` and
`Rb`).  When `t' = 0`, the cover has at most `2 * (|Ra| + |Rb|)` edges and the packing has size
`|Ra| + |Rb|`.  When `t' = 1`, either `uv` is an edge with a common neighbour `x` lying off both
`Ra` and `Rb` — so `uvx` increases the packing size to `|Ra| + |Rb| + 1` — or no such `x` exists,
in which case the front `F'` is nonempty (`|F'| ≥ 1`) and saves at least one edge in the cover
bound, leaving at most `2 * (|Ra| + |Rb|)` cover edges.  In every case `tau G ≤ 2 * nu G`.
-/

@[expose] public section

namespace Book167

open Classical SimpleGraph Relation Sum

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Two hubs -/

/-- Every triangle of `G` contains `u` or `v`. -/
def HubPair (G : SimpleGraph V) (u v : V) : Prop := ∀ t, IsTriangle G t → u ∈ t ∨ v ∈ t

/-- The vertices of the edges of `R`. -/
def ends (R : Finset (Sym2 V)) : Finset V := R.biUnion (fun e => e.toFinset)

omit [Fintype V] in
theorem mem_ends {R : Finset (Sym2 V)} {x : V} : x ∈ ends R ↔ ∃ e ∈ R, x ∈ e := by
  simp [ends]

/-- The edges of `G` whose vertices are all adjacent to `h` and different from `k`. -/
noncomputable def sideEdges (G : SimpleGraph V) (h k : V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ x ∈ e, G.Adj h x ∧ x ≠ k)

theorem mem_sideEdges {G : SimpleGraph V} {h k : V} {e : Sym2 V} :
    e ∈ sideEdges G h k ↔ (e ∈ G.edgeFinset ∧ ∀ x ∈ e, G.Adj h x ∧ x ≠ k) := Finset.mem_filter

theorem sideEdges_subset {G : SimpleGraph V} {h k : V} : sideEdges G h k ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

/-- A pair of matchings: `Ra` in the edges off `v` at `u`, `Rb` in the edges off `u` at `v`,
sharing no edge. -/
structure IsPair (G : SimpleGraph V) (u v : V) (Ra Rb : Finset (Sym2 V)) : Prop where
  a_match : IsMatchingEdges Ra
  a_sub : Ra ⊆ sideEdges G u v
  b_match : IsMatchingEdges Rb
  b_sub : Rb ⊆ sideEdges G v u
  disjoint : Disjoint Ra Rb

/-- The largest size of a pair. -/
noncomputable def pairNum (G : SimpleGraph V) (u v : V) : ℕ :=
  sSup {n | ∃ Ra Rb, IsPair G u v Ra Rb ∧ Ra.card + Rb.card = n}

theorem pairNum_bdd (G : SimpleGraph V) (u v : V) :
    ∃ n, ∀ a ∈ {n | ∃ Ra Rb, IsPair G u v Ra Rb ∧ Ra.card + Rb.card = n}, a ≤ n :=
  ⟨2 * G.edgeFinset.card, fun n hn => by
    obtain ⟨Ra, Rb, h, rfl⟩ := hn
    have h1 := Finset.card_le_card h.a_sub
    have h2 := Finset.card_le_card h.b_sub
    have h1' := Finset.card_filter_le (s := G.edgeFinset) (p := fun e => ∀ x ∈ e, G.Adj u x ∧ x ≠ v)
    have h2' := Finset.card_filter_le (s := G.edgeFinset) (p := fun e => ∀ x ∈ e, G.Adj v x ∧ x ≠ u)
    unfold sideEdges at h1 h2
    omega⟩

theorem pair_spec (G : SimpleGraph V) (u v : V) :
    ∃ Ra Rb, IsPair G u v Ra Rb ∧ Ra.card + Rb.card = pairNum G u v := by
  have hne : {n | ∃ Ra Rb, IsPair G u v Ra Rb ∧ Ra.card + Rb.card = n}.Nonempty :=
    ⟨0, ∅, ∅, ⟨isMatchingEdges_empty, by simp, isMatchingEdges_empty, by simp, by simp⟩, by simp⟩
  exact Nat.sSup_mem hne (pairNum_bdd G u v)

theorem pair_le {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb) :
    Ra.card + Rb.card ≤ pairNum G u v := by
  rw [pairNum, Nat.sSup_def (pairNum_bdd G u v)]
  have hmem : Ra.card + Rb.card ∈ {n | ∃ Ra Rb, IsPair G u v Ra Rb ∧ Ra.card + Rb.card = n} :=
    ⟨Ra, Rb, h, rfl⟩
  exact Nat.find_spec (pairNum_bdd G u v) _ hmem

theorem pairNum_eq_zero_iff {G : SimpleGraph V} {u v : V} :
    pairNum G u v = 0 ↔ ∀ Ra Rb, IsPair G u v Ra Rb → Ra = ∅ ∧ Rb = ∅ := by
  constructor
  · intro h Ra Rb hp
    have := pair_le hp
    rw [h] at this
    exact ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
  · intro h
    obtain ⟨Ra, Rb, hp, hcard⟩ := pair_spec G u v
    obtain ⟨rfl, rfl⟩ := h Ra Rb hp
    exact hcard.symm

/-! ## Endpoints -/

omit [Fintype V] in
theorem disjoint_toFinset {R : Finset (Sym2 V)} (hR : IsMatchingEdges R) {e e' : Sym2 V}
    (he : e ∈ R) (he' : e' ∈ R) (hne : e ≠ e') : Disjoint e.toFinset e'.toFinset := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact hR e he e' he' hne x (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hx')

theorem edge_card {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeFinset) : e.toFinset.card = 2 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : a ≠ b :=
      G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp ((SimpleGraph.mem_edgeFinset (G := G)).mp he))
    rw [Sym2.toFinset_mk_eq, Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]

/-- A matching on `k` edges has `2 * k` vertices. -/
theorem card_ends {R : Finset (Sym2 V)} (hR : IsMatchingEdges R) {G : SimpleGraph V}
    (hsub : R ⊆ G.edgeFinset) : (ends R).card = 2 * R.card := by
  unfold ends
  have hd : Set.PairwiseDisjoint (↑R : Set (Sym2 V)) (fun e => e.toFinset) :=
    fun e he e' he' hne => disjoint_toFinset hR (Finset.mem_coe.mp he) (Finset.mem_coe.mp he') hne
  rw [Finset.card_biUnion hd,
    Finset.sum_congr rfl (fun e he => edge_card (hsub he)), Finset.sum_const, smul_eq_mul]
  exact mul_comm _ _

omit [Fintype V] in
theorem ends_subset {R : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ R) : e.toFinset ⊆ ends R := by
  intro x hx
  rw [mem_ends]
  exact ⟨e, he, Sym2.mem_toFinset.mp hx⟩

omit [Fintype V] in
theorem mem_of_mem_edge {R : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ R) {x : V} (hx : x ∈ e) :
    x ∈ ends R := ends_subset he (Sym2.mem_toFinset.mpr hx)

omit [Fintype V] in
theorem deg_le_one_of_matching {R : Finset (Sym2 V)} (hR : IsMatchingEdges R) (x : V) : deg R x ≤ 1 := by
  unfold deg
  by_contra hcon
  have h2 : 1 < (R.filter (fun e => x ∈ e)).card := by omega
  obtain ⟨e, e', he, he', hne⟩ := Finset.one_lt_card_iff.mp h2
  exact hR e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1 hne x
    (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp he').2

omit [Fintype V] in
/-- Two edges of a matching through the same vertex coincide. -/
theorem eq_of_mem_ends {R : Finset (Sym2 V)} (hR : IsMatchingEdges R) {e e' : Sym2 V}
    (he : e ∈ R) (he' : e' ∈ R) {x : V} (hx : x ∈ e) (hx' : x ∈ e') : e = e' :=
  uniq_of_deg_le_one (deg_le_one_of_matching hR x) he hx he' hx'

/-! ## Exchange: a pair of maximum size admits neither an addition nor a swap -/

omit [Fintype V] in
theorem isMatchingEdges_insert' {R : Finset (Sym2 V)} (hR : IsMatchingEdges R) {f : Sym2 V}
    (hf : ∀ x ∈ f, x ∉ ends R) : IsMatchingEdges (insert f R) :=
  isMatchingEdges_insert hR fun v hv _e he hv' => hf v hv (mem_of_mem_edge he hv')

omit [DecidableEq V] in
theorem exists_endpoints {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∃ a b, e = s(a, b) ∧ a ≠ b := by
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨a, b, rfl, G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp
      ((SimpleGraph.mem_edgeFinset (G := G)).mp he))⟩

omit [Fintype V] in
theorem ends_mono {R R' : Finset (Sym2 V)} (h : R ⊆ R') : ends R ⊆ ends R' := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_ends.mp hx
  exact mem_ends.mpr ⟨e, h he, hxe⟩

/-- No edge of the `u`-side can be added to `Ra` while `Rb` stays: either it lies in `Rb`, or it has a
vertex on `Ra`. -/
theorem no_add_a {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    (hmax : Ra.card + Rb.card = pairNum G u v) {f : Sym2 V} (hf : f ∈ sideEdges G u v) :
    f ∈ Rb ∨ (∃ x ∈ f, x ∈ ends Ra) := by
  by_cases hfRb : f ∈ Rb
  · exact Or.inl hfRb
  · by_contra hcon
    have hall : ∀ x ∈ f, x ∉ ends Ra := fun x hx hxe => hcon (Or.inr ⟨x, hx, hxe⟩)
    have hnot : f ∉ Ra := fun hfa =>
      hall f.out.1 (Sym2.out_fst_mem f) (mem_of_mem_edge hfa (Sym2.out_fst_mem f))
    have hp : IsPair G u v (insert f Ra) Rb :=
      ⟨isMatchingEdges_insert' h.a_match hall, Finset.insert_subset hf h.a_sub,
        h.b_match, h.b_sub, Finset.disjoint_insert_left.mpr ⟨hfRb, h.disjoint⟩⟩
    have := pair_le hp
    rw [Finset.card_insert_of_notMem hnot] at this
    omega

/-- No edge of the `v`-side can be added to `Rb` while `Ra` stays. -/
theorem no_add_b {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    (hmax : Ra.card + Rb.card = pairNum G u v) {f : Sym2 V} (hf : f ∈ sideEdges G v u) :
    f ∈ Ra ∨ (∃ x ∈ f, x ∈ ends Rb) := by
  by_cases hfRa : f ∈ Ra
  · exact Or.inl hfRa
  · by_contra hcon
    have hall : ∀ x ∈ f, x ∉ ends Rb := fun x hx hxe => hcon (Or.inr ⟨x, hx, hxe⟩)
    have hnot : f ∉ Rb := fun hfb =>
      hall f.out.1 (Sym2.out_fst_mem f) (mem_of_mem_edge hfb (Sym2.out_fst_mem f))
    have hp : IsPair G u v Ra (insert f Rb) :=
      ⟨h.a_match, h.a_sub, isMatchingEdges_insert' h.b_match hall,
        Finset.insert_subset hf h.b_sub, Finset.disjoint_insert_right.mpr ⟨hfRa, h.disjoint⟩⟩
    have := pair_le hp
    rw [Finset.card_insert_of_notMem hnot] at this
    omega

theorem IsPair.swap {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb) :
    IsPair G v u Rb Ra := ⟨h.b_match, h.b_sub, h.a_match, h.a_sub, h.disjoint.symm⟩

theorem pairNum_comm (G : SimpleGraph V) (u v : V) : pairNum G v u = pairNum G u v := by
  apply le_antisymm
  · obtain ⟨Rb, Ra, hp, hcard⟩ := pair_spec G v u
    rw [← hcard, Nat.add_comm]
    exact pair_le hp.swap
  · obtain ⟨Ra, Rb, hp, hcard⟩ := pair_spec G u v
    rw [← hcard, Nat.add_comm]
    exact pair_le hp.swap

/-- **Exchange.**  Let `e₀` be an edge of `Ra` that lies on the `v`-side and whose vertices lie on no
edge of `Rb`, and let `f` be an edge of the `u`-side outside `Rb`, different from `e₀`, whose vertices
on `Ra` all lie on `e₀`.  Then `Ra - e₀ + f` and `Rb + e₀` form a pair, so a pair of maximum size has
no such configuration. -/
theorem pair_exchange {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    (hmax : Ra.card + Rb.card = pairNum G u v) {e₀ f : Sym2 V}
    (he₀ : e₀ ∈ Ra) (he₀B : e₀ ∈ sideEdges G v u) (hfree : ∀ x ∈ e₀, x ∉ ends Rb)
    (hf : f ∈ sideEdges G u v) (hfRb : f ∉ Rb) (hne : f ≠ e₀)
    (hsub : ∀ x ∈ f, x ∈ ends Ra → x ∈ e₀) : False := by
  have hsubR : ∀ x ∈ f, x ∉ ends (Ra.erase e₀) := by
    intro x hx hx'
    obtain ⟨e', he', hxe'⟩ := mem_ends.mp hx'
    have hxRa : x ∈ ends Ra := mem_of_mem_edge (Finset.erase_subset e₀ Ra he') hxe'
    have hxe₀ : x ∈ e₀ := hsub x hx hxRa
    have hne' : e' ≠ e₀ := (Finset.mem_erase.mp he').1
    exact hne' (eq_of_mem_ends h.a_match (Finset.erase_subset e₀ Ra he') he₀ hxe' hxe₀)
  have hfnot : f ∉ Ra.erase e₀ := by
    intro hfa
    have hfRa : f ∈ Ra := Finset.erase_subset e₀ Ra hfa
    obtain ⟨a, b, rfl, hab⟩ : ∃ a b, f = s(a, b) ∧ a ≠ b :=
      exists_endpoints (sideEdges_subset hf)
    exact hne (eq_of_mem_mem (hsub a mem_l (mem_of_mem_edge hfRa mem_l))
      (hsub b mem_r (mem_of_mem_edge hfRa mem_r)) hab)
  have he₀Ra : e₀ ∈ Ra := he₀
  have he₀Rb : e₀ ∉ Rb := fun hb => Finset.disjoint_left.mp h.disjoint he₀Ra hb
  have hp : IsPair G u v (insert f (Ra.erase e₀)) (insert e₀ Rb) :=
    ⟨isMatchingEdges_insert' (isMatchingEdges_subset (Finset.erase_subset e₀ Ra) h.a_match) hsubR,
      Finset.insert_subset hf ((Finset.erase_subset e₀ Ra).trans h.a_sub),
      isMatchingEdges_insert' h.b_match hfree, Finset.insert_subset he₀B h.b_sub,
      Finset.disjoint_left.mpr fun g hg hg' => by
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact hfRb ((Finset.mem_insert.mp hg').resolve_left hne)
        · have hga : g ∈ Ra := Finset.erase_subset e₀ Ra hg
          rcases Finset.mem_insert.mp hg' with rfl | hg'
          · exact (Finset.mem_erase.mp hg).1 rfl
          · exact Finset.disjoint_left.mp h.disjoint hga hg'⟩
  have := pair_le hp
  rw [Finset.card_insert_of_notMem hfnot, Finset.card_erase_of_mem he₀,
    Finset.card_insert_of_notMem he₀Rb] at this
  omega

/-- The exchange on the `v`-side. -/
theorem pair_exchange_swap {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    (hmax : Ra.card + Rb.card = pairNum G u v) {e₀ f : Sym2 V}
    (he₀ : e₀ ∈ Rb) (he₀A : e₀ ∈ sideEdges G u v) (hfree : ∀ x ∈ e₀, x ∉ ends Ra)
    (hf : f ∈ sideEdges G v u) (hfRa : f ∉ Ra) (hne : f ≠ e₀)
    (hsub : ∀ x ∈ f, x ∈ ends Rb → x ∈ e₀) : False :=
  pair_exchange h.swap (by rw [pairNum_comm]; omega) he₀ he₀A hfree hf hfRa hne hsub

/-! ## The cover and the packing -/

/-- The common neighbours of the hubs. -/
noncomputable def commonNbrs (G : SimpleGraph V) (u v : V) : Finset V :=
  Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj v x)

omit [DecidableEq V] in
theorem mem_commonNbrs {G : SimpleGraph V} {u v x : V} :
    x ∈ commonNbrs G u v ↔ (G.Adj u x ∧ G.Adj v x) := by simp [commonNbrs]

/-- The front of the pair: its edges that lie on both sides and whose vertices lie on no edge of the
other matching. -/
noncomputable def pairFront (G : SimpleGraph V) (u v : V) (Ra Rb : Finset (Sym2 V)) : Finset (Sym2 V) :=
  (Ra.filter (fun e => e ∈ sideEdges G v u ∧ ∀ x ∈ e, x ∉ ends Rb)) ∪
    (Rb.filter (fun e => e ∈ sideEdges G u v ∧ ∀ x ∈ e, x ∉ ends Ra))

/-- The hub edge is used when it exists and either the front is nonempty or a common neighbour lies
off the pair. -/
noncomputable def hubCover (G : SimpleGraph V) (u v : V) (Ra Rb : Finset (Sym2 V)) : Finset (Sym2 V) :=
  (((ends Ra \ ends (pairFront G u v Ra Rb)).image (fun x => s(u, x)) ∪
      (ends Rb \ ends (pairFront G u v Ra Rb)).image (fun x => s(v, x))) ∪ pairFront G u v Ra Rb) ∪
    (if G.Adj u v ∧ ((pairFront G u v Ra Rb).Nonempty ∨
        (commonNbrs G u v \ (ends Ra ∪ ends Rb)).Nonempty) then {s(u, v)} else ∅)

theorem mem_hubCover_u {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} {x : V}
    (hx : x ∈ ends Ra) (hxZ : x ∉ ends (pairFront G u v Ra Rb)) : s(u, x) ∈ hubCover G u v Ra Rb := by
  unfold hubCover
  simp only [Finset.mem_union, Finset.mem_image]
  refine Or.inl (Or.inl (Or.inl ⟨x, ?_, rfl⟩))
  exact Finset.mem_sdiff.mpr ⟨hx, hxZ⟩

theorem mem_hubCover_v {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} {x : V}
    (hx : x ∈ ends Rb) (hxZ : x ∉ ends (pairFront G u v Ra Rb)) : s(v, x) ∈ hubCover G u v Ra Rb := by
  unfold hubCover
  simp only [Finset.mem_union, Finset.mem_image]
  refine Or.inl (Or.inl (Or.inr ⟨x, ?_, rfl⟩))
  exact Finset.mem_sdiff.mpr ⟨hx, hxZ⟩

theorem mem_hubCover_front {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ pairFront G u v Ra Rb) : e ∈ hubCover G u v Ra Rb :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr he)))

theorem mem_hubCover_hub {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (huv : G.Adj u v)
    (h : (pairFront G u v Ra Rb).Nonempty ∨ (commonNbrs G u v \ (ends Ra ∪ ends Rb)).Nonempty) :
    s(u, v) ∈ hubCover G u v Ra Rb := by
  refine Finset.mem_union.mpr (Or.inr ?_)
  rw [ite_eq_left ⟨huv, h⟩]
  exact Finset.mem_singleton_self _

omit [DecidableEq V] in
theorem adj_edge_mem {G : SimpleGraph V} {p q : V} (h : G.Adj p q) : s(p, q) ∈ G.edgeFinset :=
  SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr h)

theorem pairFront_subset {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} :
    pairFront G u v Ra Rb ⊆ Ra ∪ Rb := by
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · exact Finset.mem_union.mpr (Or.inl (Finset.filter_subset _ _ h))
  · exact Finset.mem_union.mpr (Or.inr (Finset.filter_subset _ _ h))

theorem pairFront_card_le {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} :
    (pairFront G u v Ra Rb).card ≤ Ra.card + Rb.card :=
  (Finset.card_le_card pairFront_subset).trans (Finset.card_union_le Ra Rb)

theorem adj_of_ends_a {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    {x : V} (hx : x ∈ ends Ra) : G.Adj u x := by
  obtain ⟨e, he, hxe⟩ := mem_ends.mp hx
  exact ((mem_sideEdges.mp (h.a_sub he)).2 x hxe).1

theorem adj_of_ends_b {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    {x : V} (hx : x ∈ ends Rb) : G.Adj v x := by
  obtain ⟨e, he, hxe⟩ := mem_ends.mp hx
  exact ((mem_sideEdges.mp (h.b_sub he)).2 x hxe).1

theorem hubCover_subset {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb) :
    hubCover G u v Ra Rb ⊆ G.edgeFinset := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        exact adj_edge_mem (G := G) (adj_of_ends_a h (Finset.mem_sdiff.mp hx).1)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        exact adj_edge_mem (G := G) (adj_of_ends_b h (Finset.mem_sdiff.mp hx).1)
    · rcases Finset.mem_union.mp (pairFront_subset he) with h1 | h1
      · exact sideEdges_subset (h.a_sub h1)
      · exact sideEdges_subset (h.b_sub h1)
  · split at he
    · next hcond =>
      have : e = s(u, v) := Finset.mem_singleton.mp he
      subst this
      exact adj_edge_mem (G := G) hcond.1
    · exact absurd he (Finset.notMem_empty e)

omit [Fintype V] in
/-- Membership of an edge in a triangle, in the three shapes used below. -/
theorem edgeIn_spoke (p x y : V) : EdgeIn s(p, x) (insert p ({x, y} : Finset V)) := by
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp

omit [Fintype V] in
theorem edgeIn_spoke' (p x y : V) : EdgeIn s(p, y) (insert p ({x, y} : Finset V)) := by
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp

omit [Fintype V] in
theorem edgeIn_pair (p x y : V) : EdgeIn s(x, y) (insert p ({x, y} : Finset V)) := by
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp

omit [Fintype V] in
theorem edgeIn_hub (u v z : V) : EdgeIn s(u, v) ({u, v, z} : Finset V) := by
  intro z' hz'
  rcases Sym2.mem_iff.mp hz' with rfl | rfl <;> simp

/-- A vertex of the front lying on `Ra`: its edge of the front lies in `Ra` and on the `v`-side, and
its vertices lie on no edge of `Rb`. -/
theorem front_a {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} {x : V}
    (hx : x ∈ ends Ra) (hxF : x ∈ ends (pairFront G u v Ra Rb)) :
    ∃ e₀, e₀ ∈ Ra ∧ e₀ ∈ sideEdges G v u ∧ (∀ z ∈ e₀, z ∉ ends Rb) ∧ x ∈ e₀ ∧
      e₀ ∈ pairFront G u v Ra Rb := by
  obtain ⟨e₀, he₀, hxe₀⟩ := mem_ends.mp hxF
  rcases Finset.mem_union.mp he₀ with h0 | h0
  · exact ⟨e₀, (Finset.mem_filter.mp h0).1, (Finset.mem_filter.mp h0).2.1, (Finset.mem_filter.mp h0).2.2,
      hxe₀, he₀⟩
  · exact absurd hx ((Finset.mem_filter.mp h0).2.2 x hxe₀)

theorem front_b {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} {x : V}
    (hx : x ∈ ends Rb) (hxF : x ∈ ends (pairFront G u v Ra Rb)) :
    ∃ e₀, e₀ ∈ Rb ∧ e₀ ∈ sideEdges G u v ∧ (∀ z ∈ e₀, z ∉ ends Ra) ∧ x ∈ e₀ ∧
      e₀ ∈ pairFront G u v Ra Rb := by
  obtain ⟨e₀, he₀, hxe₀⟩ := mem_ends.mp hxF
  rcases Finset.mem_union.mp he₀ with h0 | h0
  · exact absurd hx ((Finset.mem_filter.mp h0).2.2 x hxe₀)
  · exact ⟨e₀, (Finset.mem_filter.mp h0).1, (Finset.mem_filter.mp h0).2.1, (Finset.mem_filter.mp h0).2.2,
      hxe₀, he₀⟩

/-- Off a vertex `x` of the front on `Ra`, an edge `xy` of the `u`-side either is the edge of the front
through `x`, or its other vertex lies on `Ra` and off the front. -/
theorem front_helper {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    (hmax : Ra.card + Rb.card = pairNum G u v) {x y : V}
    (hxRa : x ∈ ends Ra) (hxF : x ∈ ends (pairFront G u v Ra Rb))
    (hyu : G.Adj u y) (hyv : y ≠ v) (hxy : G.Adj x y) (hxy' : x ≠ y) :
    s(x, y) ∈ pairFront G u v Ra Rb ∨ (y ∈ ends Ra ∧ y ∉ ends (pairFront G u v Ra Rb)) := by
  obtain ⟨e₀, he₀, he₀B, hfree, hxe₀, hxF₀⟩ := front_a hxRa hxF
  have hxv : x ≠ v := fun hv => ((mem_sideEdges.mp (h.a_sub he₀)).2 x hxe₀).2 hv
  have hxu : G.Adj u x := ((mem_sideEdges.mp (h.a_sub he₀)).2 x hxe₀).1
  have hxuv : x ≠ u := (G.ne_of_adj hxu).symm
  have hvx : G.Adj v x := ((mem_sideEdges.mp he₀B).2 x hxe₀).1
  by_cases hEq : s(x, y) = e₀
  · exact Or.inl (hEq ▸ hxF₀)
  have heA : s(x, y) ∈ sideEdges G u v :=
    mem_sideEdges.mpr ⟨adj_edge_mem (G := G) hxy, fun z hz => by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ⟨hxu, hxv⟩
      · exact ⟨hyu, hyv⟩⟩
  have heRb : s(x, y) ∉ Rb := fun hb => hfree x hxe₀ (mem_of_mem_edge hb mem_l)
  have hyRa : y ∈ ends Ra := by
    by_contra hcon
    exact pair_exchange h hmax he₀ he₀B hfree heA heRb hEq fun z hz hzRa => by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hxe₀
      · exact absurd hzRa hcon
  refine Or.inr ⟨hyRa, ?_⟩
  intro hyF
  obtain ⟨e₁, he₁, he₁B, hfree₁, hye₁, hxF₁⟩ := front_a hyRa hyF
  have hvy : G.Adj v y := ((mem_sideEdges.mp he₁B).2 y hye₁).1
  have hyu' : y ≠ u := ((mem_sideEdges.mp he₁B).2 y hye₁).2
  have heB : s(x, y) ∈ sideEdges G v u :=
    mem_sideEdges.mpr ⟨adj_edge_mem (G := G) hxy, fun z hz => by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ⟨hvx, hxuv⟩
      · exact ⟨hvy, hyu'⟩⟩
  rcases no_add_b h hmax heB with hRa | hz
  · exact hEq (eq_of_mem_ends h.a_match he₀ hRa hxe₀ mem_l).symm
  · obtain ⟨z, hz, hzRb⟩ := hz
    rcases Sym2.mem_iff.mp hz with hz1 | hz1
    · exact hfree x hxe₀ (hz1 ▸ hzRb)
    · exact hfree₁ y hye₁ (hz1 ▸ hzRb)

/-- Every triangle through `u` and not through `v` is met by the cover. -/
theorem side_meets {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    (hmax : Ra.card + Rb.card = pairNum G u v) {x y : V}
    (hxu : G.Adj u x) (hyu : G.Adj u y) (hxy : G.Adj x y) (hxv : x ≠ v) (hyv : y ≠ v) (hxy' : x ≠ y) :
    ∃ e ∈ hubCover G u v Ra Rb, EdgeIn e (insert u ({x, y} : Finset V)) := by
  have heA : s(x, y) ∈ sideEdges G u v :=
    mem_sideEdges.mpr ⟨adj_edge_mem (G := G) hxy, fun z hz => by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ⟨hxu, hxv⟩
      · exact ⟨hyu, hyv⟩⟩
  -- if both lie on the pair, the case of `y` applies (the cases above are symmetric)
  by_cases hx : x ∈ ends Ra ∧ x ∉ ends (pairFront G u v Ra Rb)
  · exact ⟨s(u, x), mem_hubCover_u hx.1 hx.2, edgeIn_spoke u x y⟩
  by_cases hy : y ∈ ends Ra ∧ y ∉ ends (pairFront G u v Ra Rb)
  · exact ⟨s(u, y), mem_hubCover_u hy.1 hy.2, edgeIn_spoke' u x y⟩
  rcases no_add_a h hmax heA with heRb | ⟨z, hz, hzRa⟩
  · have hxRb : x ∈ ends Rb := mem_of_mem_edge heRb mem_l
    have hyRb : y ∈ ends Rb := mem_of_mem_edge heRb mem_r
    have hxnot : x ∉ ends Ra := by
      intro hxRa
      have hxF : x ∈ ends (pairFront G u v Ra Rb) :=
        Classical.byContradiction fun hc => hx ⟨hxRa, hc⟩
      obtain ⟨e₀, -, -, hfree, hxe₀, -⟩ := front_a hxRa hxF
      exact hfree x hxe₀ hxRb
    have hynot : y ∉ ends Ra := by
      intro hyRa
      have hyF : y ∈ ends (pairFront G u v Ra Rb) :=
        Classical.byContradiction fun hc => hy ⟨hyRa, hc⟩
      obtain ⟨e₀, -, -, hfree, hye₀, -⟩ := front_a hyRa hyF
      exact hfree y hye₀ hyRb
    have hfront : s(x, y) ∈ pairFront G u v Ra Rb :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heRb, heA, fun w hw => by
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hxnot
        · exact hynot⟩)
    exact ⟨s(x, y), mem_hubCover_front hfront, edgeIn_pair u x y⟩
  · -- one of x, y lies on Ra and, by the two cases above, on the front
    have hsplit : (x ∈ ends Ra ∧ y ∈ ends Ra) ∨ x ∈ ends Ra ∨ y ∈ ends Ra := by
      rcases Sym2.mem_iff.mp hz with hz1 | hz1
      · exact Or.inr (Or.inl (by rw [← hz1]; exact hzRa))
      · exact Or.inr (Or.inr (by rw [← hz1]; exact hzRa))
    -- the case `x` on the front
    have caseX : x ∈ ends Ra → ∃ e ∈ hubCover G u v Ra Rb, EdgeIn e (insert u ({x, y} : Finset V)) := by
      intro hxRa
      have hxF : x ∈ ends (pairFront G u v Ra Rb) :=
        Classical.byContradiction fun hc => hx ⟨hxRa, hc⟩
      rcases front_helper h hmax hxRa hxF hyu hyv hxy hxy' with hfront | ⟨hyRa, hyF⟩
      · exact ⟨s(x, y), mem_hubCover_front hfront, edgeIn_pair u x y⟩
      · exact absurd ⟨hyRa, hyF⟩ hy
    have caseY : y ∈ ends Ra → ∃ e ∈ hubCover G u v Ra Rb, EdgeIn e (insert u ({x, y} : Finset V)) := by
      intro hyRa
      have hyF : y ∈ ends (pairFront G u v Ra Rb) :=
        Classical.byContradiction fun hc => hy ⟨hyRa, hc⟩
      rcases front_helper h hmax hyRa hyF hxu hxv (SimpleGraph.Adj.symm hxy) hxy'.symm with
        hfront | ⟨hxRa, hxF⟩
      · refine ⟨s(y, x), mem_hubCover_front hfront, ?_⟩
        rw [Finset.pair_comm]
        exact edgeIn_pair u y x
      · exact absurd ⟨hxRa, hxF⟩ hx
    rcases hsplit with ⟨hxRa, hyRa⟩ | hxRa | hyRa
    · exact caseY hyRa
    · exact caseX hxRa
    · exact caseY hyRa

/-- A triangle through both hubs is met by the cover. -/
theorem t_meets {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} {z : V}
    (hz : z ∈ commonNbrs G u v) (huv : G.Adj u v) :
    ∃ e ∈ hubCover G u v Ra Rb, EdgeIn e ({u, v, z} : Finset V) := by
  by_cases hzU : (z ∈ ends Ra ∧ z ∉ ends (pairFront G u v Ra Rb)) ∨
      (z ∈ ends Rb ∧ z ∉ ends (pairFront G u v Ra Rb))
  · rcases hzU with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨s(u, z), mem_hubCover_u h1 h2, by
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
    · exact ⟨s(v, z), mem_hubCover_v h1 h2, by
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
  · have hz1 : z ∈ ends Ra → z ∈ ends (pairFront G u v Ra Rb) :=
      fun h1 => Classical.byContradiction fun hc => hzU (Or.inl ⟨h1, hc⟩)
    have hz2 : z ∈ ends Rb → z ∈ ends (pairFront G u v Ra Rb) :=
      fun h1 => Classical.byContradiction fun hc => hzU (Or.inr ⟨h1, hc⟩)
    refine ⟨s(u, v), mem_hubCover_hub huv ?_, edgeIn_hub u v z⟩
    by_cases hzP : z ∈ ends Ra ∨ z ∈ ends Rb
    · apply Or.inl
      have hmem : ∃ e, e ∈ pairFront G u v Ra Rb := by
        rcases hzP with h1 | h1
        · obtain ⟨e, he, -⟩ := mem_ends.mp (hz1 h1)
          exact ⟨e, he⟩
        · obtain ⟨e, he, -⟩ := mem_ends.mp (hz2 h1)
          exact ⟨e, he⟩
      exact hmem
    · refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨hz, fun hc => hzP (Finset.mem_union.mp hc)⟩⟩

/-- Every triangle through `u` is met by the cover. -/
theorem hubCover_meets_u {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    (hmax : Ra.card + Rb.card = pairNum G u v) {t : Finset V} (ht : IsTriangle G t) (hu : u ∈ t) :
    ∃ e ∈ hubCover G u v Ra Rb, EdgeIn e t := by
  obtain ⟨hcard, hadj⟩ := ht
  obtain ⟨x, y, hxy, hrest⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hu]; omega)
  have hxer : x ∈ t.erase u := by rw [hrest]; exact Finset.mem_insert_self x {y}
  have hyer : y ∈ t.erase u := by rw [hrest]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have hxt : x ∈ t := Finset.mem_of_mem_erase hxer
  have hyt : y ∈ t := Finset.mem_of_mem_erase hyer
  have hxni : x ≠ u := (Finset.mem_erase.mp hxer).1
  have hyni : y ≠ u := (Finset.mem_erase.mp hyer).1
  have hux : u ≠ x := hxni.symm
  have huy : u ≠ y := hyni.symm
  have hadjux : G.Adj u x := hadj _ hu _ hxt hux
  have hadjuy : G.Adj u y := hadj _ hu _ hyt huy
  have hadjxy : G.Adj x y := hadj _ hxt _ hyt hxy
  have ht' : t = insert u ({x, y} : Finset V) :=
    ((congrArg (fun s => insert u s) hrest).symm.trans (Finset.insert_erase hu)).symm
  subst ht'
  by_cases hxv : x = v
  · rw [hxv] at hadjxy hadjux ⊢
    exact t_meets (mem_commonNbrs.mpr ⟨hadjuy, hadjxy⟩) hadjux
  by_cases hyv : y = v
  · rw [hyv] at hadjxy hadjuy ⊢
    rw [Finset.pair_comm]
    exact t_meets (mem_commonNbrs.mpr ⟨hadjux, SimpleGraph.Adj.symm hadjxy⟩) hadjuy
  exact side_meets h hmax hadjux hadjuy hadjxy hxv hyv hxy

theorem hubCover_comm (G : SimpleGraph V) (u v : V) (Ra Rb : Finset (Sym2 V)) :
    hubCover G v u Rb Ra = hubCover G u v Ra Rb := by
  have hF : pairFront G v u Rb Ra = pairFront G u v Ra Rb := by
    unfold pairFront
    rw [Finset.union_comm]
  have hC : commonNbrs G v u = commonNbrs G u v := by
    ext x
    simp only [mem_commonNbrs, and_comm]
  unfold hubCover
  rw [hF, hC]
  simp only [Finset.union_comm, Sym2.eq_swap, SimpleGraph.adj_comm]

/-- Every triangle through `v` is met by the cover. -/
theorem hubCover_meets_v {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    (hmax : Ra.card + Rb.card = pairNum G u v) {t : Finset V} (ht : IsTriangle G t) (hv : v ∈ t) :
    ∃ e ∈ hubCover G u v Ra Rb, EdgeIn e t := by
  rw [← hubCover_comm G u v Ra Rb]
  exact hubCover_meets_u h.swap (by rw [pairNum_comm]; omega) ht hv

/-- Every triangle is met by the cover. -/
theorem hubCover_meets {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    (hmax : Ra.card + Rb.card = pairNum G u v) (hp : HubPair G u v) {t : Finset V}
    (ht : IsTriangle G t) : ∃ e ∈ hubCover G u v Ra Rb, EdgeIn e t := by
  rcases hp t ht with hu | hv
  · exact hubCover_meets_u h hmax ht hu
  · exact hubCover_meets_v h hmax ht hv

/-! ## The packing -/

/-- The triangle formed by a vertex `p` and an edge `e`. -/
noncomputable def hubTriple (p : V) (e : Sym2 V) : Finset V := insert p e.toFinset

omit [Fintype V] in
theorem hubTriple_eq (p a b : V) : hubTriple p s(a, b) = {p, a, b} := by
  simp [hubTriple, Sym2.toFinset_mk_eq]

omit [Fintype V] in
theorem isNClique_triple {G : SimpleGraph V} {p q r : V} (hpq : G.Adj p q) (hpr : G.Adj p r)
    (hqr : G.Adj q r) (hpq' : p ≠ q) (hpr' : p ≠ r) (hqr' : q ≠ r) :
    G.IsNClique 3 ({p, q, r} : Finset V) := by
  refine ⟨?_, Finset.card_eq_three.mpr ⟨p, q, r, hpq', hpr', hqr', rfl⟩⟩
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
  · rw [hx, hy] at hxy
    exact absurd rfl hxy
  · rw [hx, hy]
    exact hpq
  · rw [hx, hy]
    exact hpr
  · rw [hx, hy]
    exact SimpleGraph.Adj.symm hpq
  · rw [hx, hy] at hxy
    exact absurd rfl hxy
  · rw [hx, hy]
    exact hqr
  · rw [hx, hy]
    exact SimpleGraph.Adj.symm hpr
  · rw [hx, hy]
    exact SimpleGraph.Adj.symm hqr
  · rw [hx, hy] at hxy
    exact absurd rfl hxy

theorem isNClique_hubTriple {G : SimpleGraph V} {p : V} {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (hadj : ∀ x ∈ e, G.Adj p x) : G.IsNClique 3 (hubTriple p e) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
      rw [hubTriple_eq]
      exact isNClique_triple (hadj a mem_l) (hadj b mem_r)
        ((SimpleGraph.mem_edgeSet G).mp ((SimpleGraph.mem_edgeFinset (G := G)).mp he))
        (G.ne_of_adj (hadj a mem_l)) (G.ne_of_adj (hadj b mem_r))
        (G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp ((SimpleGraph.mem_edgeFinset (G := G)).mp he)))

omit [Fintype V] in
theorem hubTriple_inj (p : V) {e e' : Sym2 V} (h1 : ∀ x ∈ e, x ≠ p) (h2 : ∀ x ∈ e', x ≠ p)
    (heq : hubTriple p e = hubTriple p e') : e = e' := by
  induction e using Sym2.inductionOn with
  | _ a b =>
      induction e' using Sym2.inductionOn with
      | _ a' b' =>
          rw [hubTriple_eq, hubTriple_eq] at heq
          have hset : ({a, b} : Finset V) = {a', b'} := by
            ext x
            by_cases hxi : x = p
            · have h1a : x ≠ a := fun h => h1 a mem_l (h.symm.trans hxi)
              have h1b : x ≠ b := fun h => h1 b mem_r (h.symm.trans hxi)
              have h2a : x ≠ a' := fun h => h2 a' mem_l (h.symm.trans hxi)
              have h2b : x ≠ b' := fun h => h2 b' mem_r (h.symm.trans hxi)
              simp [h1a, h1b, h2a, h2b]
            · have h1' : (x ∈ insert p ({a, b} : Finset V)) ↔ x ∈ ({a, b} : Finset V) := by
                simp only [Finset.mem_insert, hxi, false_or]
              have h2' : (x ∈ insert p ({a', b'} : Finset V)) ↔ x ∈ ({a', b'} : Finset V) := by
                simp only [Finset.mem_insert, hxi, false_or]
              rw [← h1', ← h2', heq]
          rcases pair_eq_pair' hset with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · rw [h3, h4]
          · rw [h3, h4]
            exact (Sym2.eq_swap (a := a') (b := b')).symm

omit [Fintype V] in
theorem inter_toFinset_card_le_one {e e' : Sym2 V} (hne : e ≠ e') :
    (e.toFinset ∩ e'.toFinset).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hpq
  have hp' := Finset.mem_inter.mp hp
  have hq' := Finset.mem_inter.mp hq
  exact hne ((eq_of_mem_mem (Sym2.mem_toFinset.mp hp'.1) (Sym2.mem_toFinset.mp hq'.1) hpq).symm.trans
    (eq_of_mem_mem (Sym2.mem_toFinset.mp hp'.2) (Sym2.mem_toFinset.mp hq'.2) hpq))

omit [Fintype V] in
theorem hubTriple_inter_same {R : Finset (Sym2 V)} (hR : IsMatchingEdges R) (p : V) {e e' : Sym2 V}
    (he : e ∈ R) (he' : e' ∈ R) (hne : e ≠ e') (hnot : ∀ x ∈ e, x ≠ p) (_hnot' : ∀ x ∈ e', x ≠ p) :
    (hubTriple p e ∩ hubTriple p e').card ≤ 1 := by
  have hd := disjoint_toFinset hR he he' hne
  have hsub : hubTriple p e ∩ hubTriple p e' ⊆ {p} := by
    intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact Finset.mem_singleton.mpr hx
    · have hxe : x ∈ e := Sym2.mem_toFinset.mp hx
      rcases Finset.mem_insert.mp hx' with hx' | hx'
      · exact absurd hx' (hnot x hxe)
      · exact ((Finset.disjoint_left.mp hd) hx hx').elim
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

omit [Fintype V] in
theorem hubTriple_inter_diff {u v : V} {e e' : Sym2 V} (hne : e ≠ e') (huv : u ≠ v)
    (hu : ∀ x ∈ e', x ≠ u) (hv : ∀ x ∈ e, x ≠ v) :
    (hubTriple u e ∩ hubTriple v e').card ≤ 1 := by
  have hsub : hubTriple u e ∩ hubTriple v e' ⊆ e.toFinset ∩ e'.toFinset := by
    intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rcases Finset.mem_insert.mp hx' with hx' | hx'
      · exact absurd (hx.symm.trans hx') huv
      · exact absurd hx (hu x (Sym2.mem_toFinset.mp hx'))
    · rcases Finset.mem_insert.mp hx' with hx' | hx'
      · exact absurd hx' (hv x (Sym2.mem_toFinset.mp hx))
      · exact Finset.mem_inter.mpr ⟨hx, hx'⟩
  exact (Finset.card_le_card hsub).trans (inter_toFinset_card_le_one hne)

/-- The triangles of a pair. -/
noncomputable def hubPacking (u v : V) (Ra Rb : Finset (Sym2 V)) : Finset (Finset V) :=
  Ra.image (hubTriple u) ∪ Rb.image (hubTriple v)

/-- The four facts about the vertices of a pair used below. -/
theorem pair_not {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb) :
    (∀ e ∈ Ra, ∀ x ∈ e, x ≠ v) ∧ (∀ e ∈ Ra, ∀ x ∈ e, x ≠ u) ∧ (∀ e ∈ Rb, ∀ x ∈ e, x ≠ u) ∧
      (∀ e ∈ Rb, ∀ x ∈ e, x ≠ v) :=
  ⟨fun _e he x hx => ((mem_sideEdges.mp (h.a_sub he)).2 x hx).2,
    fun _e he x hx => (G.ne_of_adj ((mem_sideEdges.mp (h.a_sub he)).2 x hx).1).symm,
    fun _e he x hx => ((mem_sideEdges.mp (h.b_sub he)).2 x hx).2,
    fun _e he x hx => (G.ne_of_adj ((mem_sideEdges.mp (h.b_sub he)).2 x hx).1).symm⟩

theorem isTrianglePacking_hubPacking {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)}
    (h : IsPair G u v Ra Rb) (huv : u ≠ v) : G.IsTrianglePacking (hubPacking u v Ra Rb) := by
  obtain ⟨hnotAv, hnotAu, hnotBu, hnotBv⟩ := pair_not h
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      exact isNClique_hubTriple (sideEdges_subset (h.a_sub he))
        fun x hx => ((mem_sideEdges.mp (h.a_sub he)).2 x hx).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      exact isNClique_hubTriple (sideEdges_subset (h.b_sub he))
        fun x hx => ((mem_sideEdges.mp (h.b_sub he)).2 x hx).1
  · intro s hs t ht hne
    rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp ht
      by_cases hEq : e = e'
      · exact absurd (by rw [hEq]) hne
      · exact hubTriple_inter_same h.a_match u he he' hEq (hnotAu e he) (hnotAu e' he')
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp ht
      exact hubTriple_inter_diff (fun hEq => Finset.disjoint_left.mp h.disjoint he (by rw [hEq]; exact he'))
        huv (hnotBu e' he') (hnotAv e he)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp ht
      exact hubTriple_inter_diff (fun hEq => Finset.disjoint_left.mp h.disjoint he' (by rw [← hEq]; exact he))
        huv.symm (hnotAv e' he') (hnotBu e he)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp ht
      by_cases hEq : e = e'
      · exact absurd (by rw [hEq]) hne
      · exact hubTriple_inter_same h.b_match v he he' hEq (hnotBv e he) (hnotBv e' he')

theorem hubPacking_card {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb)
    (huv : u ≠ v) : (hubPacking u v Ra Rb).card = Ra.card + Rb.card := by
  obtain ⟨hnotAv, hnotAu, hnotBu, hnotBv⟩ := pair_not h
  have hdisj : Disjoint (Ra.image (hubTriple u)) (Rb.image (hubTriple v)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp ht
    obtain ⟨e', he', hEq'⟩ := Finset.mem_image.mp ht'
    have hu : u ∈ hubTriple v e' := by
      rw [hEq', ← hEq]
      exact Finset.mem_insert_self u e.toFinset
    simp only [hubTriple, Finset.mem_insert] at hu
    rcases hu with hu | hu
    · exact huv hu
    · exact (hnotBu e' he' u (Sym2.mem_toFinset.mp hu)) rfl
  rw [hubPacking, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn,
    Finset.card_image_of_injOn]
  · exact fun e he e' he' hEq => hubTriple_inj v (hnotBv e he) (hnotBv e' he') hEq
  · exact fun e he e' he' hEq => hubTriple_inj u (hnotAu e he) (hnotAu e' he') hEq

omit [Fintype V] in
theorem hubTriple_not_mem_side {u v : V} {e : Sym2 V} (huv : u ≠ v) (hv : ∀ x ∈ e, x ≠ v) :
    v ∉ hubTriple u e := by
  intro hmem
  simp only [hubTriple, Finset.mem_insert, Sym2.mem_toFinset] at hmem
  rcases hmem with h | h
  · exact huv h.symm
  · exact (hv v h) rfl

omit [Fintype V] in
theorem hubTriple_not_mem_of {u x : V} {e : Sym2 V} (hx : x ≠ u) (hx' : x ∉ e) :
    x ∉ hubTriple u e := by
  intro hmem
  simp only [hubTriple, Finset.mem_insert, Sym2.mem_toFinset] at hmem
  rcases hmem with h | h
  · exact hx h
  · exact hx' h

omit [Fintype V] in
theorem not_mem_hubTriple_of_not_mem {u x : V} {e : Sym2 V} (h : x ∉ hubTriple u e) :
    x ≠ u ∧ x ∉ e := by
  refine ⟨fun h' => h (Finset.mem_insert.mpr (Or.inl h')), fun h' =>
    h (Finset.mem_insert.mpr (Or.inr (Sym2.mem_toFinset.mpr h')))⟩

/-! ## The size of the cover -/

theorem hubCover_card_le {G : SimpleGraph V} {u v : V} {Ra Rb : Finset (Sym2 V)} (h : IsPair G u v Ra Rb) :
    (hubCover G u v Ra Rb).card ≤ 2 * (Ra.card + Rb.card) - (pairFront G u v Ra Rb).card +
      (if G.Adj u v ∧ ((pairFront G u v Ra Rb).Nonempty ∨
        (commonNbrs G u v \ (ends Ra ∪ ends Rb)).Nonempty) then 1 else 0) := by
  have hFaM : IsMatchingEdges (Ra.filter (fun e => e ∈ sideEdges G v u ∧ ∀ x ∈ e, x ∉ ends Rb)) :=
    isMatchingEdges_subset (Finset.filter_subset _ _) h.a_match
  have hFbM : IsMatchingEdges (Rb.filter (fun e => e ∈ sideEdges G u v ∧ ∀ x ∈ e, x ∉ ends Ra)) :=
    isMatchingEdges_subset (Finset.filter_subset _ _) h.b_match
  have hA : (ends Ra).card = 2 * Ra.card := card_ends h.a_match (h.a_sub.trans sideEdges_subset)
  have hB : (ends Rb).card = 2 * Rb.card := card_ends h.b_match (h.b_sub.trans sideEdges_subset)
  have hFa2 : (ends (Ra.filter (fun e => e ∈ sideEdges G v u ∧ ∀ x ∈ e, x ∉ ends Rb))).card =
      2 * (Ra.filter (fun e => e ∈ sideEdges G v u ∧ ∀ x ∈ e, x ∉ ends Rb)).card :=
    card_ends hFaM ((Finset.filter_subset _ _).trans (h.a_sub.trans sideEdges_subset))
  have hFb2 : (ends (Rb.filter (fun e => e ∈ sideEdges G u v ∧ ∀ x ∈ e, x ∉ ends Ra))).card =
      2 * (Rb.filter (fun e => e ∈ sideEdges G u v ∧ ∀ x ∈ e, x ∉ ends Ra)).card :=
    card_ends hFbM ((Finset.filter_subset _ _).trans (h.b_sub.trans sideEdges_subset))
  have hZa : ends (Ra.filter (fun e => e ∈ sideEdges G v u ∧ ∀ x ∈ e, x ∉ ends Rb)) ⊆
      ends Ra ∩ ends (pairFront G u v Ra Rb) := by
    intro x hx
    refine Finset.mem_inter.mpr ⟨ends_mono (Finset.filter_subset _ _) hx, ?_⟩
    rw [mem_ends]
    obtain ⟨e, he, hxe⟩ := mem_ends.mp hx
    exact ⟨e, Finset.mem_union.mpr (Or.inl (by
      show e ∈ Ra.filter (fun e => e ∈ sideEdges G v u ∧ ∀ x ∈ e, x ∉ ends Rb)
      exact he)), hxe⟩
  have hZb : ends (Rb.filter (fun e => e ∈ sideEdges G u v ∧ ∀ x ∈ e, x ∉ ends Ra)) ⊆
      ends Rb ∩ ends (pairFront G u v Ra Rb) := by
    intro x hx
    refine Finset.mem_inter.mpr ⟨ends_mono (Finset.filter_subset _ _) hx, ?_⟩
    rw [mem_ends]
    obtain ⟨e, he, hxe⟩ := mem_ends.mp hx
    exact ⟨e, Finset.mem_union.mpr (Or.inr he), hxe⟩
  have hca := Finset.card_le_card hZa
  have hcb := Finset.card_le_card hZb
  have hsa := Finset.card_sdiff_add_card_inter (s := ends Ra) (t := ends (pairFront G u v Ra Rb))
  have hsb := Finset.card_sdiff_add_card_inter (s := ends Rb) (t := ends (pairFront G u v Ra Rb))
  have h6 : (pairFront G u v Ra Rb).card ≤
      (Ra.filter (fun e => e ∈ sideEdges G v u ∧ ∀ x ∈ e, x ∉ ends Rb)).card +
        (Rb.filter (fun e => e ∈ sideEdges G u v ∧ ∀ x ∈ e, x ∉ ends Ra)).card := by
    unfold pairFront
    exact Finset.card_union_le _ _
  have hif : (if G.Adj u v ∧ ((pairFront G u v Ra Rb).Nonempty ∨
        (commonNbrs G u v \ (ends Ra ∪ ends Rb)).Nonempty) then ({s(u, v)} : Finset (Sym2 V)) else ∅).card ≤
      (if G.Adj u v ∧ ((pairFront G u v Ra Rb).Nonempty ∨
        (commonNbrs G u v \ (ends Ra ∪ ends Rb)).Nonempty) then 1 else 0) := by
    split <;> simp
  unfold hubCover
  have h1 := Finset.card_union_le
    (((ends Ra \ ends (pairFront G u v Ra Rb)).image (fun x => s(u, x)) ∪
      (ends Rb \ ends (pairFront G u v Ra Rb)).image (fun x => s(v, x))) ∪ pairFront G u v Ra Rb)
    (if G.Adj u v ∧ ((pairFront G u v Ra Rb).Nonempty ∨
        (commonNbrs G u v \ (ends Ra ∪ ends Rb)).Nonempty) then {s(u, v)} else ∅)
  have h2 := Finset.card_union_le
    ((ends Ra \ ends (pairFront G u v Ra Rb)).image (fun x => s(u, x)) ∪
      (ends Rb \ ends (pairFront G u v Ra Rb)).image (fun x => s(v, x))) (pairFront G u v Ra Rb)
  have h3 := Finset.card_union_le
    ((ends Ra \ ends (pairFront G u v Ra Rb)).image (fun x => s(u, x)))
    ((ends Rb \ ends (pairFront G u v Ra Rb)).image (fun x => s(v, x)))
  have h4 : ((ends Ra \ ends (pairFront G u v Ra Rb)).image (fun x => s(u, x))).card ≤
      (ends Ra \ ends (pairFront G u v Ra Rb)).card := Finset.card_image_le
  have h5 : ((ends Rb \ ends (pairFront G u v Ra Rb)).image (fun x => s(v, x))).card ≤
      (ends Rb \ ends (pairFront G u v Ra Rb)).card := Finset.card_image_le
  omega

/-! ## The theorem -/

omit [Fintype V] in
theorem isNClique_hub_triangle {G : SimpleGraph V} {u v z : V} (hadjuv : G.Adj u v) (hadjuz : G.Adj u z)
    (hadjvz : G.Adj v z) : G.IsNClique 3 ({u, v, z} : Finset V) :=
  isNClique_triple hadjuv hadjuz hadjvz (G.ne_of_adj hadjuv) (G.ne_of_adj hadjuz) (G.ne_of_adj hadjvz)

/-- Adding the triangle through both hubs and a common neighbour off the pair to the packing of a
pair keeps it a packing and makes it one larger. -/
theorem isTrianglePacking_insert_T {G : SimpleGraph V} {u v z : V} {Ra Rb : Finset (Sym2 V)}
    (h : IsPair G u v Ra Rb) (huv : u ≠ v) (hadjuv : G.Adj u v) (hadjuz : G.Adj u z) (hadjvz : G.Adj v z)
    (hz1 : z ∉ ends Ra) (hz2 : z ∉ ends Rb) :
    G.IsTrianglePacking (insert ({u, v, z} : Finset V) (hubPacking u v Ra Rb)) ∧
      (insert ({u, v, z} : Finset V) (hubPacking u v Ra Rb)).card = Ra.card + Rb.card + 1 := by
  obtain ⟨hnotAv, hnotAu, hnotBu, hnotBv⟩ := pair_not h
  have hzu : z ≠ u := (G.ne_of_adj hadjuz).symm
  have hzv : z ≠ v := (G.ne_of_adj hadjvz).symm
  have hzue : z ∉ ends Ra := hz1
  have hcl : G.IsNClique 3 ({u, v, z} : Finset V) := isNClique_hub_triangle hadjuv hadjuz hadjvz
  have hbase := isTrianglePacking_hubPacking h huv
  have hnotT : ∀ e ∈ Ra, z ∉ hubTriple u e := fun e he =>
    hubTriple_not_mem_of hzu (fun hcz => hz1 (mem_of_mem_edge he hcz))
  have hnotT' : ∀ e ∈ Rb, z ∉ hubTriple v e := fun e he =>
    hubTriple_not_mem_of hzv (fun hcz => hz2 (mem_of_mem_edge he hcz))
  have hvA : ∀ e ∈ Ra, v ∉ hubTriple u e := fun e he => hubTriple_not_mem_side huv (hnotAv e he)
  have huB : ∀ e ∈ Rb, u ∉ hubTriple v e := fun e he => hubTriple_not_mem_side huv.symm (hnotBu e he)
  have hnt : ({u, v, z} : Finset V) ∉ hubPacking u v Ra Rb := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hm | hm
    · obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp hm
      have hv : v ∈ hubTriple u e := by
        rw [hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      exact hvA e he hv
    · obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp hm
      have hu : u ∈ hubTriple v e := by
        rw [hEq]
        exact Finset.mem_insert_self _ _
      exact huB e he hu
  have hinter : ∀ s ∈ hubPacking u v Ra Rb, (s ∩ ({u, v, z} : Finset V)).card ≤ 1 := by
    intro s hs
    rcases Finset.mem_union.mp hs with hm | hm
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm
      have hsub : hubTriple u e ∩ ({u, v, z} : Finset V) ⊆ {u} := by
        intro x hx
        obtain ⟨hx, hx'⟩ := Finset.mem_inter.mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with hx' | hx' | hx'
        · exact Finset.mem_singleton.mpr hx'
        · exact absurd (hx' ▸ hx) (hvA e he)
        · exact absurd (hx' ▸ hx) (hnotT e he)
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm
      have hsub : hubTriple v e ∩ ({u, v, z} : Finset V) ⊆ {v} := by
        intro x hx
        obtain ⟨hx, hx'⟩ := Finset.mem_inter.mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with hx' | hx' | hx'
        · exact absurd (hx' ▸ hx) (huB e he)
        · exact Finset.mem_singleton.mpr hx'
        · exact absurd (hx' ▸ hx) (hnotT' e he)
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  refine ⟨⟨fun s hs => ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hcl
    · exact hbase.1 s hs
  · intro s hs t ht hne
    rcases Finset.mem_insert.mp hs with rfl | hs <;> rcases Finset.mem_insert.mp ht with rfl | ht
    · exact absurd rfl hne
    · rw [Finset.inter_comm]
      exact hinter t ht
    · exact hinter s hs
    · exact hbase.2 (Finset.mem_coe.mpr hs) (Finset.mem_coe.mpr ht) hne
  · rw [Finset.card_insert_of_notMem hnt, hubPacking_card h huv]

/-- **The Two-Hub Theorem.**  If two distinct vertices `u`, `v` meet every triangle of `G`, then
`tau G ≤ 2 * nu G`. -/
theorem two_hub_thm {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hp : HubPair G u v) :
    tau G ≤ 2 * nu G := by
  obtain ⟨Ra, Rb, h, hmax⟩ := pair_spec G u v
  have hcover : IsTriangleCover G (hubCover G u v Ra Rb) :=
    ⟨hubCover_subset h, fun t ht => hubCover_meets h hmax hp ht⟩
  have hcard := hubCover_card_le h
  have hP := le_nu (isTrianglePacking_hubPacking h huv)
  rw [hubPacking_card h huv] at hP
  by_cases hfree : ∃ z ∈ commonNbrs G u v, z ∉ ends Ra ∧ z ∉ ends Rb ∧ G.Adj u v
  · obtain ⟨z, hzc, hz1, hz2, hadjuv⟩ := hfree
    obtain ⟨hc1, hc2⟩ := mem_commonNbrs.mp hzc
    obtain ⟨hPT, hPc⟩ := isTrianglePacking_insert_T h huv hadjuv hc1 hc2 hz1 hz2
    have hnu : Ra.card + Rb.card + 1 ≤ nu G := by
      rw [← hPc]
      exact le_nu hPT
    have hF := pairFront_card_le (G := G) (u := u) (v := v) (Ra := Ra) (Rb := Rb)
    refine le_trans (tau_le hcover) ?_
    split at hcard <;> omega
  · have hcond : G.Adj u v ∧ ((pairFront G u v Ra Rb).Nonempty ∨
        (commonNbrs G u v \ (ends Ra ∪ ends Rb)).Nonempty) →
        1 ≤ (pairFront G u v Ra Rb).card := by
      rintro ⟨hadjuv, hN⟩
      rcases hN with hN | hN
      · exact Finset.Nonempty.card_pos hN
      · obtain ⟨z, hz⟩ := hN
        obtain ⟨hzc, hzp⟩ := Finset.mem_sdiff.mp hz
        exact absurd ⟨z, hzc, fun hc => hzp (Finset.mem_union.mpr (Or.inl hc)),
          fun hc => hzp (Finset.mem_union.mpr (Or.inr hc)), hadjuv⟩ hfree
    by_cases hc : G.Adj u v ∧ ((pairFront G u v Ra Rb).Nonempty ∨
        (commonNbrs G u v \ (ends Ra ∪ ends Rb)).Nonempty)
    · rw [ite_eq_left hc] at hcard
      have := hcond hc
      have hF := pairFront_card_le (G := G) (u := u) (v := v) (Ra := Ra) (Rb := Rb)
      exact le_trans (tau_le hcover) (by omega)
    · rw [ite_eq_right hc] at hcard
      exact le_trans (tau_le hcover) (by omega)

/-- The cover produced by the proof, bounded by twice any packing bound. -/
theorem two_hub_cover_le {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hp : HubPair G u v) {k : ℕ}
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) :
    ∃ X : Finset (Sym2 V), IsTriangleCover G X ∧ X.card ≤ 2 * k := by
  obtain ⟨Ra, Rb, h, hmax⟩ := pair_spec G u v
  have hP := hk _ (isTrianglePacking_hubPacking h huv)
  rw [hubPacking_card h huv] at hP
  refine ⟨hubCover G u v Ra Rb, ⟨hubCover_subset h, fun t ht => hubCover_meets h hmax hp ht⟩, ?_⟩
  by_cases hfree : ∃ z ∈ commonNbrs G u v, z ∉ ends Ra ∧ z ∉ ends Rb ∧ G.Adj u v
  · obtain ⟨z, hzc, hz1, hz2, hadjuv⟩ := hfree
    obtain ⟨hc1, hc2⟩ := mem_commonNbrs.mp hzc
    obtain ⟨hPT, hPc⟩ := isTrianglePacking_insert_T h huv hadjuv hc1 hc2 hz1 hz2
    have hk' : Ra.card + Rb.card + 1 ≤ k := by rw [← hPc]; exact hk _ hPT
    have hcard := hubCover_card_le h
    split at hcard <;> omega
  · have hcard := hubCover_card_le h
    by_cases hc : G.Adj u v ∧ ((pairFront G u v Ra Rb).Nonempty ∨
        (commonNbrs G u v \ (ends Ra ∪ ends Rb)).Nonempty)
    · rw [ite_eq_left hc] at hcard
      have hpos : 1 ≤ (pairFront G u v Ra Rb).card := by
        rcases hc.2 with hN | hN
        · exact Finset.Nonempty.card_pos hN
        · obtain ⟨z, hz⟩ := hN
          obtain ⟨hzc, hzp⟩ := Finset.mem_sdiff.mp hz
          exact absurd ⟨z, hzc, fun hc' => hzp (Finset.mem_union.mpr (Or.inl hc')),
            fun hc' => hzp (Finset.mem_union.mpr (Or.inr hc')), hc.1⟩ hfree
      have hF := pairFront_card_le (G := G) (u := u) (v := v) (Ra := Ra) (Rb := Rb)
      exact le_trans hcard (by omega)
    · rw [ite_eq_right hc] at hcard
      exact le_trans hcard (by omega)

omit [Fintype V] in
/-- The hubs of a book over a triangle-free core meet every triangle of the book. -/
theorem book_hubPair (C : SimpleGraph V) (hC : C.CliqueFree 3) :
    HubPair (book C) (inr false) (inr true) := by
  rintro t ⟨hcard, hadj⟩
  rcases Classical.em (inr false ∈ t ∨ inr true ∈ t) with h | h
  · exact h
  have h0 : inr false ∉ t := fun ha => h (Or.inl ha)
  have h1 : inr true ∉ t := fun hb => h (Or.inr hb)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hmemx : x ∈ ({x, y, z} : Finset (V ⊕ Bool)) := Finset.mem_insert_self _ _
  have hmemy : y ∈ ({x, y, z} : Finset (V ⊕ Bool)) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmemz : z ∈ ({x, y, z} : Finset (V ⊕ Bool)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨x₀, rfl⟩ := exists_core_of_not_hub (fun h' => h0 (h' ▸ hmemx)) (fun h' => h1 (h' ▸ hmemx))
  obtain ⟨y₀, rfl⟩ := exists_core_of_not_hub (fun h' => h0 (h' ▸ hmemy)) (fun h' => h1 (h' ▸ hmemy))
  obtain ⟨z₀, rfl⟩ := exists_core_of_not_hub (fun h' => h0 (h' ▸ hmemz)) (fun h' => h1 (h' ▸ hmemz))
  have hA1 : C.Adj x₀ y₀ := (book_adj_core C).mp (hadj _ hmemx _ hmemy hxy)
  have hA2 : C.Adj x₀ z₀ := (book_adj_core C).mp (hadj _ hmemx _ hmemz hxz)
  have hA3 : C.Adj y₀ z₀ := (book_adj_core C).mp (hadj _ hmemy _ hmemz hyz)
  exact (hC {x₀, y₀, z₀} (SimpleGraph.is3Clique_iff.mpr ⟨x₀, y₀, z₀, hA1, hA2, hA3, rfl⟩)).elim

/-- The Book Lemma of the first version follows from the Two-Hub Theorem (a second proof, which needs
no hypothesis on the edges of the core). -/
theorem book_lemma_of_two_hub (C : SimpleGraph V) (hC : C.CliqueFree 3) :
    tau (book C) ≤ 2 * nu (book C) :=
  two_hub_thm (by simp) (book_hubPair C hC)

/-- **The upstream shape.**  The statement of `Erdos167.erdos_167` holds for every graph in which two
distinct vertices meet every triangle. -/
theorem two_hub_erdos_167_thm {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hp : HubPair G u v)
    (k : ℕ) (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) :
    G.CanBeMadeTriangleFree (2 * k) := by
  obtain ⟨X, hX, hcard⟩ := two_hub_cover_le huv hp hk
  exact canBeMadeTriangleFree_of_cover hX hcard

end Book167

end
