module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Core definitions and structural lemmas for the Book Inequality

This file is self-contained modulo Mathlib.  A graph is a `SimpleGraph V` on a finite type and
an *edge set* is a `Finset (Sym2 V)`.

* `Is2Matching G M`: every vertex lies in at most two edges of `M`.
* `Even2Matching G M`: a 2-matching whose edge set is the disjoint union of two matchings.
  Equivalently (see the README) every component of `(V, M)` is a path or an even cycle;
  equivalently `(V, M)` contains no odd cycle.
* `Is2Cover G S F`: every edge has an endpoint in `S` or lies in `F`.
* `beta G` is the maximum size of an `Even2Matching` and `f G` the minimum cost
  `2 * |S| + |F|` of a 2-cover.

The structural results are: a component of a 2-matching contains at most two vertices of
degree one (`comp_degOne_le_two`), and the recolouring augmentation lemma `even2_augment`.
-/

@[expose] public section

namespace Book167

open Classical SimpleGraph Relation

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Definitions -/

omit [Fintype V] in
/-- Degree of `v` in the edge set `M`. -/
def deg (M : Finset (Sym2 V)) (v : V) : ℕ := (M.filter (fun e => v ∈ e)).card

/-- A 2-matching of `G`: a set of edges of `G` in which every vertex has degree at most 2. -/
structure Is2Matching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop where
  subset : M ⊆ G.edgeFinset
  deg_le_two : ∀ v : V, deg M v ≤ 2

/-- A matching: no two distinct edges share a vertex. -/
def IsMatchingEdges (P : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → ∀ v : V, v ∈ e → v ∉ e'

/-- A 2-matching without odd cycles: its edge set is the disjoint union of two matchings. -/
def Even2Matching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  Is2Matching G M ∧ ∃ red blue : Finset (Sym2 V),
    IsMatchingEdges red ∧ IsMatchingEdges blue ∧ Disjoint red blue ∧ red ∪ blue = M

/-- A 2-cover of `G`: every edge has an endpoint in `S` or lies in `F`. -/
structure Is2Cover (G : SimpleGraph V) (S : Finset V) (F : Finset (Sym2 V)) : Prop where
  sub : F ⊆ G.edgeFinset
  covers : ∀ e ∈ G.edgeFinset, (∃ v ∈ e, v ∈ S) ∨ e ∈ F

/-- Maximum size of a 2-matching without odd cycles. -/
noncomputable def beta (G : SimpleGraph V) : ℕ := sSup {n | ∃ M, Even2Matching G M ∧ M.card = n}

/-- Minimum cost of a 2-cover. -/
noncomputable def f (G : SimpleGraph V) : ℕ := sInf {n | ∃ S F, Is2Cover G S F ∧ 2 * S.card + F.card = n}

/-! ## Basic API -/

omit [Fintype V] [DecidableEq V] in
theorem isMatchingEdges_empty : IsMatchingEdges (∅ : Finset (Sym2 V)) := by
  simp [IsMatchingEdges]

theorem even2Matching_empty (G : SimpleGraph V) : Even2Matching G ∅ :=
  ⟨⟨by simp, by intro v; simp [deg]⟩, ∅, ∅, isMatchingEdges_empty, isMatchingEdges_empty, by simp, by simp⟩

theorem beta_set_nonempty (G : SimpleGraph V) :
    {n | ∃ M, Even2Matching G M ∧ M.card = n}.Nonempty :=
  ⟨0, ∅, even2Matching_empty G, by simp⟩

theorem beta_bdd (G : SimpleGraph V) : BddAbove {n | ∃ M, Even2Matching G M ∧ M.card = n} := by
  refine ⟨G.edgeFinset.card, fun n hn => ?_⟩
  obtain ⟨M, hM, rfl⟩ := hn
  exact Finset.card_le_card hM.1.subset

theorem beta_bdd' (G : SimpleGraph V) : ∃ n, ∀ a ∈ {n | ∃ M, Even2Matching G M ∧ M.card = n}, a ≤ n := by
  obtain ⟨c, hc⟩ := beta_bdd G
  exact ⟨c, hc⟩

theorem beta_spec (G : SimpleGraph V) : ∃ M, Even2Matching G M ∧ M.card = beta G := by
  have h : ∃ M, Even2Matching G M ∧ M.card = beta G := Nat.sSup_mem (beta_set_nonempty G) (beta_bdd G)
  exact h

theorem le_beta {G : SimpleGraph V} {M : Finset (Sym2 V)} (h : Even2Matching G M) :
    M.card ≤ beta G := by
  rw [beta, Nat.sSup_def (beta_bdd' G)]
  have hmem : M.card ∈ {n | ∃ M', Even2Matching G M' ∧ M'.card = n} := ⟨M, h, rfl⟩
  exact Nat.find_spec (beta_bdd' G) M.card hmem

omit [DecidableEq V] in
theorem f_le {G : SimpleGraph V} {S : Finset V} {F : Finset (Sym2 V)} (h : Is2Cover G S F) :
    f G ≤ 2 * S.card + F.card :=
  Nat.sInf_le (show 2 * S.card + F.card ∈ {n | ∃ S F, Is2Cover G S F ∧ 2 * S.card + F.card = n}
    from ⟨S, F, h, rfl⟩)

omit [DecidableEq V] in
theorem f_spec (G : SimpleGraph V) : ∃ S F, Is2Cover G S F ∧ f G = 2 * S.card + F.card := by
  have hne : {n | ∃ S F, Is2Cover G S F ∧ 2 * S.card + F.card = n}.Nonempty :=
    ⟨G.edgeFinset.card, ∅, G.edgeFinset, ⟨by simp, fun e he => Or.inr he⟩, by simp⟩
  have h : ∃ S F, Is2Cover G S F ∧ 2 * S.card + F.card = f G := Nat.sInf_mem hne
  obtain ⟨S, F, h, hn⟩ := h
  exact ⟨S, F, h, hn.symm⟩

/-! ## Degree bookkeeping -/

omit [Fintype V] in
theorem deg_sum (M : Finset (Sym2 V)) (v : V) :
    deg M v = ∑ e ∈ M, (if v ∈ e then (1 : ℕ) else 0) := by
  rw [deg, Finset.card_filter]

omit [Fintype V] in
theorem deg_pos_of_mem {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ M) {v : V} (hv : v ∈ e) :
    0 < deg M v := by
  unfold deg
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  have hmem : e ∈ M.filter (fun e' => v ∈ e') := Finset.mem_filter.mpr ⟨he, hv⟩
  rw [Finset.card_eq_zero] at h0
  rw [h0] at hmem
  exact Finset.notMem_empty e hmem

omit [Fintype V] in
theorem deg_insert {M : Finset (Sym2 V)} {a : Sym2 V} (h : a ∉ M) (v : V) :
    deg (insert a M) v = if v ∈ a then deg M v + 1 else deg M v := by
  rw [deg_sum, deg_sum, Finset.sum_insert h]
  by_cases hva : v ∈ a
  · simp [hva]
    omega
  · simp [hva]

omit [Fintype V] in
theorem deg_erase {M : Finset (Sym2 V)} {a : Sym2 V} (h : a ∈ M) (v : V) :
    deg (M.erase a) v = if v ∈ a then deg M v - 1 else deg M v := by
  by_cases hva : v ∈ a
  · rw [deg, deg, Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨h, hva⟩),
      ite_eq_left hva]
  · rw [deg, deg, Finset.filter_erase,
      Finset.erase_eq_of_notMem (fun hc => hva ((Finset.mem_filter.mp hc : a ∈ M ∧ v ∈ a).2)),
      ite_eq_right hva]

omit [Fintype V] in
theorem uniq_of_deg_le_one {M : Finset (Sym2 V)} {v : V} (hv : deg M v ≤ 1) {e e' : Sym2 V}
    (he : e ∈ M) (hve : v ∈ e) (he' : e' ∈ M) (hve' : v ∈ e') : e = e' :=
  Finset.card_le_one.mp hv e (Finset.mem_filter.mpr ⟨he, hve⟩) e' (Finset.mem_filter.mpr ⟨he', hve'⟩)

omit [Fintype V] in
theorem two_edges_deg {M : Finset (Sym2 V)} {e e' : Sym2 V} (he : e ∈ M) {v : V} (hv : v ∈ e)
    (he' : e' ∈ M) (hv' : v ∈ e') (hne : e ≠ e') : 2 ≤ deg M v := by
  have hsub : {e, e'} ⊆ M.filter (fun a => v ∈ a) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨he, hv⟩
    · exact Finset.mem_filter.mpr ⟨he', hv'⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at this
  unfold deg
  omega

/-! ## Small facts about `Sym2` -/

omit [Fintype V] [DecidableEq V] in
theorem eq_of_mem_mem {e : Sym2 V} {a b : V} (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) :
    s(a, b) = e := by
  induction e using Sym2.inductionOn with
  | _ p q =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · simp [Sym2.eq_swap]
    · exact absurd rfl hab

omit [Fintype V] [DecidableEq V] in
theorem mem_l {a b : V} : a ∈ s(a, b) := Sym2.mem_mk_left a b

omit [Fintype V] [DecidableEq V] in
theorem mem_r {a b : V} : b ∈ s(a, b) := Sym2.mem_mk_right a b

omit [DecidableEq V] in
theorem ne_of_mem_edge {G : SimpleGraph V} {M : Finset (Sym2 V)} (hsub : M ⊆ G.edgeFinset)
    {p q : V} (h : s(p, q) ∈ M) : p ≠ q :=
  G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp ((SimpleGraph.mem_edgeFinset (G := G)).mp (hsub h)))

omit [Fintype V] [DecidableEq V] in
theorem eq_swap_or_eq {p q p' q' : V} (h : s(p, q) = s(p', q')) :
    p = p' ∧ q = q' ∨ p = q' ∧ q = p' := by
  rcases (Sym2.mk_eq_mk_iff (p := (p, q)) (q := (p', q'))).mp h with h1 | h1
  · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-! ## The graph of an edge set and its components -/

/-- The graph with vertex set `V` and edge set `M`. -/
def edgeGraph (M : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (M : Set (Sym2 V))

omit [Fintype V] [DecidableEq V] in
theorem edgeGraph_adj {M : Finset (Sym2 V)} {a b : V} :
    (edgeGraph M).Adj a b ↔ s(a, b) ∈ M ∧ a ≠ b := by
  simp [edgeGraph, SimpleGraph.fromEdgeSet_adj]

/-- The component of `x` in `(V, M)`. -/
noncomputable def comp (M : Finset (Sym2 V)) (x : V) : Finset V :=
  Finset.univ.filter (fun y => (edgeGraph M).Reachable x y)

omit [DecidableEq V] in
theorem mem_comp {M : Finset (Sym2 V)} {x y : V} :
    y ∈ comp M x ↔ (edgeGraph M).Reachable x y := by simp [comp]

omit [DecidableEq V] in
theorem reach_comp {M : Finset (Sym2 V)} {x y z : V} (hy : y ∈ comp M x)
    (h : (edgeGraph M).Adj y z) : z ∈ comp M x :=
  mem_comp.mpr ((mem_comp.mp hy).trans h.reachable)

/-- `K` is closed under the edges of `M`. -/
def Closed (M : Finset (Sym2 V)) (K : Finset V) : Prop :=
  ∀ e ∈ M, ∀ a b : V, a ∈ e → b ∈ e → a ≠ b → a ∈ K → b ∈ K

omit [DecidableEq V] in
theorem comp_closed (M : Finset (Sym2 V)) (x : V) : Closed M (comp M x) := by
  intro e he a b ha hb hab haK
  exact reach_comp haK (edgeGraph_adj.mpr ⟨by rw [eq_of_mem_mem ha hb hab]; exact he, hab⟩)

theorem reach_last {α : Type u} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : b = a ∨ ∃ c, r c b := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hcb _ => exact Or.inr ⟨_, hcb⟩

theorem reach_first {α : Type u} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : b = a ∨ ∃ c, r a c := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hcb ih =>
    rcases ih with rfl | ⟨c, hc⟩
    · exact Or.inr ⟨_, hcb⟩
    · exact Or.inr ⟨c, hc⟩

omit [Fintype V] in
theorem reach_eq_self_of_deg_zero {M : Finset (Sym2 V)} {x y : V}
    (h : (edgeGraph M).Reachable x y) (hx : deg M x = 0) : y = x := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  rcases reach_first h with rfl | ⟨c, hc⟩
  · rfl
  · exact absurd (deg_pos_of_mem (edgeGraph_adj.mp hc).1 (mem_l (a := x) (b := c))) (by omega)

omit [Fintype V] [DecidableEq V] in
theorem reach_of_mem {M : Finset (Sym2 V)} {p q : V} (h : s(p, q) ∈ M) (hpq : p ≠ q) :
    (edgeGraph M).Reachable p q := (edgeGraph_adj.mpr ⟨h, hpq⟩).reachable

omit [Fintype V] in
theorem not_reach_of_deg_zero {M : Finset (Sym2 V)} {x y : V} (hxy : x ≠ y)
    (hx : deg M x = 0) : ¬ (edgeGraph M).Reachable x y := fun h =>
  hxy (reach_eq_self_of_deg_zero (M := M) (x := x) (y := y) h hx).symm

theorem deg_pos_of_mem_comp {M : Finset (Sym2 V)} {x y : V} (hy : y ∈ comp M x) (hne : y ≠ x) :
    0 < deg M y := by
  rw [mem_comp, SimpleGraph.reachable_iff_reflTransGen] at hy
  rcases reach_last hy with h | ⟨c, hc⟩
  · exact absurd h hne
  · exact deg_pos_of_mem (edgeGraph_adj.mp hc).1 (mem_r (a := c) (b := y))

/-! ## Components: connectedness, edge count, and degree-one vertices -/

/-- `e` has all its endpoints in `K`. -/
def within (e : Sym2 V) (K : Finset V) : Prop := ∀ ⦃a : V⦄, a ∈ e → a ∈ K

omit [Fintype V] [DecidableEq V] in
theorem within_iff {p q : V} {K : Finset V} : within s(p, q) K ↔ (p ∈ K ∧ q ∈ K) := by
  unfold within
  simp only [Sym2.mem_iff]
  constructor
  · intro h
    exact ⟨h (Or.inl rfl), h (Or.inr rfl)⟩
  · rintro ⟨hp, hq⟩ a (rfl | rfl)
    · exact hp
    · exact hq

/-- The edges of `M` lying entirely in `K`. -/
noncomputable def inK (M : Finset (Sym2 V)) (K : Finset V) : Finset (Sym2 V) :=
  M.filter (fun e => within e K)

omit [Fintype V] [DecidableEq V] in
theorem mem_inK {M : Finset (Sym2 V)} {K : Finset V} {e : Sym2 V} :
    e ∈ inK M K ↔ (e ∈ M ∧ within e K) := Finset.mem_filter

omit [Fintype V] [DecidableEq V] in
theorem inK_subset {M : Finset (Sym2 V)} {K : Finset V} : inK M K ⊆ M := Finset.filter_subset _ _

omit [Fintype V] [DecidableEq V] in
theorem mem_inK_of_mem' {M : Finset (Sym2 V)} {K : Finset V} (hK : Closed M K) {e : Sym2 V}
    (he : e ∈ M) {p q : V} (hpq : p ≠ q) (hp : p ∈ e) (hq : q ∈ e) (h : p ∈ K ∨ q ∈ K) :
    e ∈ inK M K := by
  have heq : s(p, q) = e := eq_of_mem_mem hp hq hpq
  subst heq
  rw [mem_inK]
  refine ⟨he, within_iff.mpr ?_⟩
  rcases h with h | h
  · exact ⟨h, hK _ he p q mem_l mem_r hpq h⟩
  · exact ⟨hK _ he q p mem_r mem_l hpq.symm h, h⟩

omit [DecidableEq V] in
theorem mem_inK_comp_of_mem {G : SimpleGraph V} {M : Finset (Sym2 V)} (hsub : M ⊆ G.edgeFinset)
    {e : Sym2 V} (he : e ∈ M) {v : V} (hve : v ∈ e) : e ∈ inK M (comp M v) := by
  induction e using Sym2.inductionOn with
  | _ p q =>
    exact mem_inK_of_mem' (comp_closed M v) he (ne_of_mem_edge hsub he) mem_l
      mem_r (by
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact Or.inl (Iff.mpr mem_comp (SimpleGraph.Reachable.refl v))
        · exact Or.inr (Iff.mpr mem_comp (SimpleGraph.Reachable.refl v)))

omit [DecidableEq V] in
/-- If all endpoints of `e` lie in `K` and `e' ∈ M` shares a vertex with `e`, then all endpoints
of `e'` lie in `K` as well. -/
theorem share_inK {G : SimpleGraph V} {M : Finset (Sym2 V)} {K : Finset V}
    (hsub : M ⊆ G.edgeFinset) (hK : Closed M K) {e e' : Sym2 V} (he : e ∈ inK M K)
    (he' : e' ∈ M) {v : V} (hv : v ∈ e) (hv' : v ∈ e') : e' ∈ inK M K := by
  have hvK : v ∈ K := (mem_inK.mp he).2 hv
  induction e' using Sym2.inductionOn with
  | _ p q =>
    rw [mem_inK]
    refine ⟨he', within_iff.mpr ?_⟩
    have hpq := ne_of_mem_edge hsub he'
    rcases Sym2.mem_iff.mp hv' with rfl | rfl
    · exact ⟨hvK, hK _ he' _ _ mem_l mem_r hpq hvK⟩
    · exact ⟨hK _ he' _ _ mem_r mem_l hpq.symm hvK, hvK⟩

omit [DecidableEq V] in
theorem comp_connected (M : Finset (Sym2 V)) (x : V) :
    ((edgeGraph M).induce (comp M x : Set V)).Connected := by
  have hne : Nonempty ↥(comp M x : Set V) := ⟨x, by simp [comp]⟩
  refine ⟨?_⟩
  intro a b
  have key : ∀ y : V, Relation.ReflTransGen (edgeGraph M).Adj (a : V) y →
      ∀ hy : y ∈ comp M x,
        ((edgeGraph M).induce (comp M x : Set V)).Reachable a ⟨y, hy⟩ := by
    intro y h
    induction h with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | @tail c d _ hcd ih =>
      intro hd
      have hc : c ∈ comp M x := reach_comp hd (SimpleGraph.Adj.symm hcd)
      exact (ih hc).trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hcd))
  have hreach : Relation.ReflTransGen (edgeGraph M).Adj (a : V) (b : V) :=
    Iff.mp (SimpleGraph.reachable_iff_reflTransGen _ _)
      ((mem_comp.mp (Finset.mem_coe.mp a.2)).symm.trans (mem_comp.mp (Finset.mem_coe.mp b.2)))
  exact key _ hreach (Finset.mem_coe.mp b.2)

omit [DecidableEq V] in
theorem comp_card_le (M : Finset (Sym2 V)) (x : V) :
    (comp M x).card ≤ (inK M (comp M x)).card + 1 := by
  have h := (comp_connected M x).card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at h
  have hcoe : Fintype.card ↥(comp M x : Set V) = (comp M x).card := by simp
  rw [hcoe] at h
  refine h.trans (Nat.add_le_add_right ?_ 1)
  refine Finset.card_le_card_of_injOn (fun e => Sym2.map (Function.Embedding.subtype _) e) ?_ ?_
  · intro e he
    induction e using Sym2.inductionOn with
    | _ p q =>
      have he' : (edgeGraph M).Adj (p : V) (q : V) :=
        SimpleGraph.induce_adj.mp ((SimpleGraph.mem_edgeSet _).mp
          ((SimpleGraph.mem_edgeFinset (G := (edgeGraph M).induce (comp M x : Set V))).mp he))
      have hadj : (edgeGraph M).Adj (p : V) (q : V) :=
        SimpleGraph.induce_adj.mp ((SimpleGraph.mem_edgeSet _).mp he')
      obtain ⟨hm, _⟩ := edgeGraph_adj.mp hadj
      refine mem_inK.mpr ⟨hm, ?_⟩
      show within s((p : V), (q : V)) (comp M x)
      rw [within_iff]
      exact ⟨Finset.mem_coe.mp p.2, Finset.mem_coe.mp q.2⟩
  · intro e he e' he' hmap
    induction e using Sym2.inductionOn with
    | _ p q =>
      induction e' using Sym2.inductionOn with
      | _ p' q' =>
        have hm : s((p : V), (q : V)) = s((p' : V), (q' : V)) := hmap
        rcases eq_swap_or_eq hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Subtype.ext h1, Subtype.ext h2]
        · rw [Subtype.ext h1, Subtype.ext h2]
          simp [Sym2.eq_swap]

theorem sum_deg_closed (G : SimpleGraph V) {M : Finset (Sym2 V)} (hsub : M ⊆ G.edgeFinset)
    (K : Finset V) (hK : Closed M K) :
    ∑ a ∈ K, deg M a = 2 * (inK M K).card := by
  rw [Finset.sum_congr rfl (fun a _ => deg_sum M a), Finset.sum_comm]
  have h2 : ∀ e ∈ M, (∑ a ∈ K, (if a ∈ e then (1 : ℕ) else 0))
      = if e ∈ inK M K then 2 else 0 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ p q =>
      have hpq : p ≠ q := ne_of_mem_edge hsub he
      by_cases hp : p ∈ K
      · have hq : q ∈ K := hK _ he p q mem_l mem_r hpq hp
        have hf : K.filter (fun a => a ∈ s(p, q)) = {p, q} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (rfl | rfl)
            · exact ⟨hp, Or.inl rfl⟩
            · exact ⟨hq, Or.inr rfl⟩
        rw [← Finset.card_filter, hf, Finset.card_insert_of_notMem (by simp [hpq]),
          Finset.card_singleton]
        simp only [show s(p, q) ∈ inK M K from mem_inK.mpr ⟨he, within_iff.mpr ⟨hp, hq⟩⟩, ite_true]
      · have hq : q ∉ K := fun hq' => hp (hK _ he q p mem_r mem_l hpq.symm hq')
        have hf : K.filter (fun a => a ∈ s(p, q)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          rcases Sym2.mem_iff.mp (Finset.mem_filter.mp ha).2 with rfl | rfl
          · exact hp (Finset.mem_filter.mp ha).1
          · exact hq (Finset.mem_filter.mp ha).1
        rw [← Finset.card_filter, hf, Finset.card_empty]
        simp only [show s(p, q) ∉ inK M K from fun hwithin => hp (within_iff.mp (mem_inK.mp hwithin).2).1,
          ite_false]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
  have hfilt : M.filter (fun e => e ∈ inK M K) = inK M K := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨inK_subset h, h⟩⟩
  rw [hfilt, Finset.sum_const]
  exact Nat.mul_comm _ _

theorem comp_degOne_le_two {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : Is2Matching G M)
    (x : V) : ((comp M x).filter (fun a => deg M a = 1)).card ≤ 2 := by
  by_cases hcard : (comp M x).card ≤ 2
  · exact le_trans (Finset.card_filter_le _ _) hcard
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ comp M x, y ≠ x := by
    by_contra hall
    have hsub : comp M x ⊆ {x} := by
      intro z hz
      rw [Finset.mem_singleton]
      by_contra hzx
      exact hall ⟨z, hz, hzx⟩
    have h1 : (comp M x).card ≤ ({x} : Finset V).card := Finset.card_le_card hsub
    rw [Finset.card_singleton] at h1
    omega
  have hy' : Relation.ReflTransGen (edgeGraph M).Adj x y :=
    Iff.mp (SimpleGraph.reachable_iff_reflTransGen _ _) (mem_comp.mp hy)
  have hxpos : 0 < deg M x := by
    rcases reach_first hy' with h | ⟨c, hc⟩
    · exact absurd h hyx
    · exact deg_pos_of_mem (edgeGraph_adj.mp hc).1 mem_l
  have hpos : ∀ a ∈ comp M x, 0 < deg M a := by
    intro a ha
    by_cases hax : a = x
    · rw [hax]; exact hxpos
    · exact deg_pos_of_mem_comp ha hax
  have hsum := sum_deg_closed G hM.subset (comp M x) (comp_closed M x)
  have hpoint : ∀ a ∈ comp M x, deg M a = if deg M a = 1 then (1 : ℕ) else 2 := by
    intro a ha
    have hle := hM.deg_le_two a
    have hgt := hpos a ha
    by_cases h1 : deg M a = 1
    · simp only [ite_eq_left h1]
      exact h1
    · simp only [ite_eq_right h1]
      have h2 : deg M a = 2 := by omega
      exact h2
  have h1 : ((comp M x).filter (fun a => deg M a = 1)).card
      = ∑ a ∈ comp M x, (if deg M a = 1 then (1 : ℕ) else 0) := Finset.card_filter _ _
  have h2 : ((comp M x).filter (fun a => ¬deg M a = 1)).card
      = ∑ a ∈ comp M x, (if deg M a = 1 then (0 : ℕ) else 1) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h1 : deg M a = 1
    · simp only [ite_eq_right (not_not.mpr h1), ite_eq_left h1]
    · simp only [ite_eq_left h1, ite_eq_right h1]
  have hpt : ∀ a ∈ comp M x, (if deg M a = 1 then (1 : ℕ) else 0)
      + (if deg M a = 1 then 0 else 1) = 1 := by
    intro a _
    by_cases h1 : deg M a = 1
    · simp only [ite_eq_left h1]
    · simp only [ite_eq_right h1]
  have hsumid : (∑ a ∈ comp M x, (if deg M a = 1 then (1 : ℕ) else 0))
      + (∑ a ∈ comp M x, (if deg M a = 1 then (0 : ℕ) else 1)) = (comp M x).card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpt]
    simp
  rw [← h1, ← h2] at hsumid
  have hsplit : ∑ a ∈ comp M x, deg M a
      = 2 * (comp M x).card - ((comp M x).filter (fun a => deg M a = 1)).card := by
    have hpoint2 : ∀ a ∈ comp M x, (if deg M a = 1 then (1 : ℕ) else 2)
        = (if deg M a = 1 then 1 else 0) + (if deg M a = 1 then 0 else 1)
          + (if deg M a = 1 then 0 else 1) := by
      intro a _
      by_cases h1 : deg M a = 1
      · simp only [ite_eq_left h1]
      · simp only [ite_eq_right h1]
    rw [Finset.sum_congr rfl hpoint, Finset.sum_congr rfl hpoint2,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← h1, ← h2]
    omega
  have hle := comp_card_le M x
  omega

/-! ## Toggling colours and augmentation -/

/-- A toggle set: whenever it contains an edge of `M`, it contains every edge of `M` that
shares a vertex with it. -/
def Toggle (M T : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ T, ∀ e' ∈ M, ∀ v : V, v ∈ e → v ∈ e' → e' ∈ T

omit [DecidableEq V] in
theorem toggle_inK {G : SimpleGraph V} {M : Finset (Sym2 V)} {K : Finset V}
    (hsub : M ⊆ G.edgeFinset) (hK : Closed M K) : Toggle M (inK M K) :=
  fun _e he _e' hm _v hv hv' => share_inK hsub hK he hm hv hv'

omit [Fintype V] [DecidableEq V] in
theorem toggle_empty {M : Finset (Sym2 V)} : Toggle M ∅ := by
  intro e he
  exact absurd he (Finset.notMem_empty e)

/-- The colour of `e` after toggling on `T₁` and `T₂`. -/
def tog (A T₁ T₂ : Finset (Sym2 V)) (e : Sym2 V) : Bool :=
  xor (xor (decide (e ∈ A)) (decide (e ∈ T₁))) (decide (e ∈ T₂))

theorem tog_left_inj : ∀ a a' b c : Bool, xor (xor a b) c = xor (xor a' b) c → a = a' := by
  decide

omit [Fintype V] in
/-- Two distinct edges of `M` sharing a vertex get different colours under every toggle. -/
theorem tog_key {M A B T₁ T₂ : Finset (Sym2 V)} (hA : IsMatchingEdges A) (hB : IsMatchingEdges B)
    (hu : A ∪ B = M) (h₁ : Toggle M T₁) (h₂ : Toggle M T₂) {e e' : Sym2 V} (hm : e ∈ M)
    (hm' : e' ∈ M) (hne : e ≠ e') {v : V} (hv : v ∈ e) (hv' : v ∈ e') :
    tog A T₁ T₂ e ≠ tog A T₁ T₂ e' := by
  have inAB : ∀ e ∈ M, e ∈ A ∨ e ∈ B := fun e he => Finset.mem_union.mp (by rw [hu]; exact he)
  have key : (e ∈ A) ≠ (e' ∈ A) := by
    intro hEq
    by_cases hAe : e ∈ A
    · have hAe' : e' ∈ A := by rw [← hEq]; exact hAe
      exact hA e hAe e' hAe' hne v hv hv'
    · have hBe : e ∈ B := (inAB e hm).resolve_left hAe
      have hAe' : e' ∉ A := by rw [← hEq]; exact hAe
      have hBe' : e' ∈ B := (inAB e' hm').resolve_left hAe'
      exact hB e hBe e' hBe' hne v hv hv'
  have hT₁ : decide (e ∈ T₁) = decide (e' ∈ T₁) := by
    by_cases h : e ∈ T₁
    · simp [h, h₁ e h e' hm' v hv hv']
    · by_cases h' : e' ∈ T₁
      · exact absurd (h₁ e' h' e hm v hv' hv) h
      · simp [h, h']
  have hT₂ : decide (e ∈ T₂) = decide (e' ∈ T₂) := by
    by_cases h : e ∈ T₂
    · simp [h, h₂ e h e' hm' v hv hv']
    · by_cases h' : e' ∈ T₂
      · exact absurd (h₂ e' h' e hm v hv' hv) h
      · simp [h, h']
  intro heq
  rw [tog, tog, hT₁, hT₂] at heq
  exact key (by simpa using tog_left_inj _ _ _ _ heq)

omit [Fintype V] in
theorem isMatchingEdges_insert {R : Finset (Sym2 V)} {a : Sym2 V} (hR : IsMatchingEdges R)
    (ha : ∀ v ∈ a, ∀ e ∈ R, v ∉ e) : IsMatchingEdges (insert a R) := by
  intro e he e' he' hne v hv hv'
  rcases Finset.mem_insert.mp he with heq | heR
  · rcases Finset.mem_insert.mp he' with heq' | heR'
    · exact absurd (heq.trans heq'.symm) hne
    · subst heq; exact ha v hv e' heR' hv'
  · rcases Finset.mem_insert.mp he' with heq' | heR'
    · subst heq'; exact ha v hv' e heR hv
    · exact hR e heR e' heR' hne v hv hv'

omit [Fintype V] in
theorem colouring_of_tog {M A B T₁ T₂ : Finset (Sym2 V)} (hA : IsMatchingEdges A)
    (hB : IsMatchingEdges B) (hu : A ∪ B = M) (h₁ : Toggle M T₁) (h₂ : Toggle M T₂) :
    IsMatchingEdges (M.filter (fun e => tog A T₁ T₂ e)) ∧
      IsMatchingEdges (M.filter (fun e => !tog A T₁ T₂ e)) ∧
      Disjoint (M.filter (fun e => tog A T₁ T₂ e)) (M.filter (fun e => !tog A T₁ T₂ e)) ∧
      (M.filter (fun e => tog A T₁ T₂ e)) ∪ (M.filter (fun e => !tog A T₁ T₂ e)) = M := by
  have key : ∀ e e' : Sym2 V, e ∈ M → e' ∈ M → e ≠ e' → ∀ v, v ∈ e → v ∈ e' →
      tog A T₁ T₂ e ≠ tog A T₁ T₂ e' := fun e e' hm hm' hne v hv hv' =>
    tog_key hA hB hu h₁ h₂ hm hm' hne hv hv'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he e' he' hne v hv hv'
    exact key e e' (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1 hne v hv hv'
      (by rw [(Finset.mem_filter.mp he).2, (Finset.mem_filter.mp he').2])
  · intro e he e' he' hne v hv hv'
    have h := key e e' (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1 hne v hv hv'
    have h1' := (Finset.mem_filter.mp he).2
    have h2' := (Finset.mem_filter.mp he').2
    simp only [Bool.not_eq_true'] at h1' h2'
    rw [h1', h2'] at h
    simp at h
  · rw [Finset.disjoint_left]
    intro e he he'
    have h1' := (Finset.mem_filter.mp he).2
    have h2' := (Finset.mem_filter.mp he').2
    simp only [Bool.not_eq_true'] at h2'
    rw [h2'] at h1'
    exact Bool.noConfusion h1'
  · ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      by_cases ht : tog A T₁ T₂ e = true
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr ⟨h, by simpa using ht⟩

/-- **Augmentation lemma.**  If `x` and `y` each lie on at most one edge of a 2-matching `M`
without odd cycles, `xy` is an edge outside `M`, and `x`, `y` lie in different components of
`(V, M)`, then `M ∪ {xy}` is again a 2-matching without odd cycles. -/
theorem even2_augment {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : Even2Matching G M)
    {x y : V} (hxy : x ≠ y) (hx : deg M x ≤ 1) (hy : deg M y ≤ 1)
    (hr : ¬ (edgeGraph M).Reachable x y) (he : s(x, y) ∈ G.edgeFinset) :
    Even2Matching G (insert s(x, y) M) := by
  obtain ⟨h2, A, B, hA, hB, hd, hu⟩ := hM
  have hsub := h2.subset
  have hKx : ∀ e ∈ M, x ∈ e → e ∈ inK M (comp M x) := fun e he hxe => mem_inK_comp_of_mem hsub he hxe
  have hKy : ∀ e ∈ M, y ∈ e → e ∈ inK M (comp M y) := fun e he hye => mem_inK_comp_of_mem hsub he hye
  have hdisj : Disjoint (comp M x) (comp M y) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    have h1 : (edgeGraph M).Reachable x a := mem_comp.mp ha
    have h2 : (edgeGraph M).Reachable y a := mem_comp.mp ha'
    exact hr (h1.trans h2.symm)
  have hnoBoth : ∀ e ∈ M, e ∈ inK M (comp M x) → e ∈ inK M (comp M y) → False := by
    intro e he h1 h2
    induction e using Sym2.inductionOn with
    | _ p q =>
      have hpx : p ∈ comp M x := (within_iff.mp (mem_inK.mp h1).2).1
      have hpy : p ∈ comp M y := (within_iff.mp (mem_inK.mp h2).2).1
      exact (Finset.disjoint_left.mp hdisj) hpx hpy
  -- the toggle set for `x`
  obtain ⟨T₁, hT₁, hT₁x, hT₁y⟩ : ∃ T, Toggle M T ∧ (∀ e ∈ M, x ∈ e → (e ∈ T ↔ e ∈ A)) ∧
      (∀ e ∈ M, y ∈ e → e ∉ T) := by
    by_cases hfx : ∃ e ∈ A, x ∈ e
    · refine ⟨inK M (comp M x), toggle_inK hsub (comp_closed M x), ?_, ?_⟩
      · intro e hm hxe
        constructor
        · intro _
          obtain ⟨e₀, he₀, hx₀⟩ := hfx
          rw [← uniq_of_deg_le_one hx (by rw [← hu]; exact Finset.mem_union_left B he₀) hx₀ hm hxe]
          exact he₀
        · intro _
          exact hKx e hm hxe
      · intro e hm hye h
        exact hnoBoth e hm h (hKy e hm hye)
    · refine ⟨∅, toggle_empty, ?_, ?_⟩
      · intro e hm hxe
        constructor
        · intro h
          exact absurd h (Finset.notMem_empty e)
        · intro h
          exact absurd ⟨e, h, hxe⟩ hfx
      · intro e hm hye h
        exact absurd h (Finset.notMem_empty e)
  -- the toggle set for `y`
  obtain ⟨T₂, hT₂, hT₂y, hT₂x⟩ : ∃ T, Toggle M T ∧ (∀ e ∈ M, y ∈ e → (e ∈ T ↔ e ∈ A)) ∧
      (∀ e ∈ M, x ∈ e → e ∉ T) := by
    by_cases hfy : ∃ e ∈ A, y ∈ e
    · refine ⟨inK M (comp M y), toggle_inK hsub (comp_closed M y), ?_, ?_⟩
      · intro e hm hye
        constructor
        · intro _
          obtain ⟨e₀, he₀, hy₀⟩ := hfy
          rw [← uniq_of_deg_le_one hy (by rw [← hu]; exact Finset.mem_union_left B he₀) hy₀ hm hye]
          exact he₀
        · intro _
          exact hKy e hm hye
      · intro e hm hxe h
        exact hnoBoth e hm (hKx e hm hxe) h
    · refine ⟨∅, toggle_empty, ?_, ?_⟩
      · intro e hm hye
        constructor
        · intro h
          exact absurd h (Finset.notMem_empty e)
        · intro h
          exact absurd ⟨e, h, hye⟩ hfy
      · intro e hm hxe h
        exact absurd h (Finset.notMem_empty e)
  obtain ⟨hred, hblue, hdd, huu⟩ := colouring_of_tog hA hB hu hT₁ hT₂
  have hcolx : ∀ e ∈ M, x ∈ e → tog A T₁ T₂ e = false := by
    intro e hm hxe
    have h3 : decide (e ∈ T₁) = decide (e ∈ A) := decide_eq_decide.mpr (hT₁x e hm hxe)
    have h4 : decide (e ∈ T₂) = false := by simp [hT₂x e hm hxe]
    rw [tog, h3, h4]
    simp
  have hcoly : ∀ e ∈ M, y ∈ e → tog A T₁ T₂ e = false := by
    intro e hm hye
    have h3 : decide (e ∈ T₂) = decide (e ∈ A) := decide_eq_decide.mpr (hT₂y e hm hye)
    have h4 : decide (e ∈ T₁) = false := by simp [hT₁y e hm hye]
    rw [tog, h3, h4]
    simp
  have hnotM : s(x, y) ∉ M := fun hm => hr (reach_of_mem hm hxy)
  have hnx : ∀ e ∈ M.filter (fun e => tog A T₁ T₂ e), x ∉ e := by
    intro e he hxe
    have h1 := (Finset.mem_filter.mp he).2
    rw [hcolx e (Finset.mem_filter.mp he).1 hxe] at h1
    exact Bool.noConfusion h1
  have hny : ∀ e ∈ M.filter (fun e => tog A T₁ T₂ e), y ∉ e := by
    intro e he hye
    have h1 := (Finset.mem_filter.mp he).2
    rw [hcoly e (Finset.mem_filter.mp he).1 hye] at h1
    exact Bool.noConfusion h1
  refine ⟨⟨?_, ?_⟩, insert s(x, y) (M.filter (fun e => tog A T₁ T₂ e)),
    M.filter (fun e => !tog A T₁ T₂ e), ?_, hblue, ?_, ?_⟩
  · exact Finset.insert_subset he hsub
  · intro v
    rw [deg_insert hnotM]
    split
    · rename_i hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · omega
      · omega
    · exact h2.deg_le_two v
  · refine isMatchingEdges_insert hred ?_
    intro w hw f hf hwf
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hnx f hf hwf
    · exact hny f hf hwf
  · rw [Finset.disjoint_left]
    intro e he he'
    rcases Finset.mem_insert.mp he with rfl | h
    · exact hnotM (Finset.filter_subset _ _ he')
    · exact (Finset.disjoint_left.mp hdd) h he'
  · rw [Finset.insert_union, huu]

end Book167

end
