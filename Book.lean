module

public import BookInequality
public import Pinned

/-!
# The Book Lemma

For every finite simple graph `C` that is triangle-free and has at least one edge, the *book*
`book C` — two adjacent hubs both joined to every vertex of `C`, with the core `C` supplying the
remaining edges — satisfies Tuza's inequality.  In the shape of the upstream statement
`Erdos167.erdos_167` (google-deepmind/formal-conjectures):

`∀ k, (∀ T, (book C).IsTrianglePacking T → T.card ≤ k) → (book C).CanBeMadeTriangleFree (2 * k)`

and in terms of the covering and packing numbers, `tau (book C) ≤ 2 * nu (book C)`.

The proof combines the Book Inequality `f C ≤ 2 * beta C - 1` with two elementary facts.

* A 2-cover `(S, F)` of `C` of cost `2 * |S| + |F|` gives a triangle cover of `book C` of size at
  most `1 + 2 * |S| + |F|`: the hub edge, both spokes at every vertex of `S`, and the lifts of
  the edges of `F`.
* A splitting of a 2-matching `M` into two matchings `red`, `blue` gives `|M|` pairwise
  edge-disjoint triangles: `{hub₁, x, y}` for `xy ∈ red` and `{hub₂, x, y}` for `xy ∈ blue`.

Since `1 + 2 * |S| + |F| ≤ 2 * beta C = 2 * |M| ≤ 2 * nu (book C)`, the lemma follows.
-/

@[expose] public section

namespace Book167

open Classical SimpleGraph Relation Sum

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Triangles and covers -/

/-- A triangle of `G`: three pairwise adjacent vertices. -/
def IsTriangle (G : SimpleGraph V) (t : Finset V) : Prop :=
  t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y

/-- `e` lies in the triangle `t`: both endpoints of `e` are vertices of `t`. -/
def EdgeIn (e : Sym2 V) (t : Finset V) : Prop := ∀ v ∈ e, v ∈ t

/-- A triangle cover: a set of edges of `G` meeting every triangle. -/
def IsTriangleCover (G : SimpleGraph V) (X : Finset (Sym2 V)) : Prop :=
  X ⊆ G.edgeFinset ∧ ∀ t, IsTriangle G t → ∃ e ∈ X, EdgeIn e t

/-- Minimum size of a triangle cover. -/
noncomputable def tau (G : SimpleGraph V) : ℕ := sInf {n | ∃ X, IsTriangleCover G X ∧ X.card = n}

/-- Maximum size of a triangle packing, in the sense of the upstream `SimpleGraph.IsTrianglePacking`. -/
noncomputable def nu (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ T : Finset (Finset V), G.IsTrianglePacking T ∧ T.card = n}

omit [Fintype V] [DecidableEq V] in
theorem isNClique_of_isTriangle {G : SimpleGraph V} {t : Finset V} (h : IsTriangle G t) :
    G.IsNClique 3 t := ⟨fun x hx y hy hxy => h.2 x hx y hy hxy, h.1⟩

omit [Fintype V] [DecidableEq V] in
theorem isTriangle_of_isNClique {G : SimpleGraph V} {t : Finset V} (h : G.IsNClique 3 t) :
    IsTriangle G t := ⟨h.card_eq, fun _x hx _y hy hxy => h.isClique hx hy hxy⟩

omit [DecidableEq V] in
theorem tau_le {G : SimpleGraph V} {X : Finset (Sym2 V)} (h : IsTriangleCover G X) : tau G ≤ X.card :=
  Nat.sInf_le (show X.card ∈ {n | ∃ X, IsTriangleCover G X ∧ X.card = n} from ⟨X, h, rfl⟩)

theorem nu_bdd (G : SimpleGraph V) :
    ∃ n, ∀ a ∈ {n | ∃ T : Finset (Finset V), G.IsTrianglePacking T ∧ T.card = n}, a ≤ n := by
  refine ⟨(Finset.univ : Finset (Finset V)).card, fun n hn => ?_⟩
  obtain ⟨T, _, rfl⟩ := hn
  exact Finset.card_le_card (Finset.subset_univ T)

theorem le_nu {G : SimpleGraph V} {T : Finset (Finset V)} (h : G.IsTrianglePacking T) :
    T.card ≤ nu G := by
  rw [nu, Nat.sSup_def (nu_bdd G)]
  have hmem : T.card ∈ {n | ∃ T : Finset (Finset V), G.IsTrianglePacking T ∧ T.card = n} :=
    ⟨T, h, rfl⟩
  exact Nat.find_spec (nu_bdd G) T.card hmem

omit [DecidableEq V] in
/-- A triangle cover of size `m` shows that `G` can be made triangle-free by deleting at most `m`
edges, in the sense of the upstream `SimpleGraph.CanBeMadeTriangleFree`. -/
theorem canBeMadeTriangleFree_of_cover {G : SimpleGraph V} {X : Finset (Sym2 V)}
    (h : IsTriangleCover G X) {m : ℕ} (hm : X.card ≤ m) : G.CanBeMadeTriangleFree m := by
  refine ⟨X, fun e he => (SimpleGraph.mem_edgeFinset (G := G)).mp (h.1 he), hm, ?_⟩
  intro t ht
  obtain ⟨e, he, hE⟩ := h.2 t (isTriangle_of_isNClique (ht.mono (G.deleteEdges_le _)))
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hae : a ∈ t := hE a (Sym2.mem_mk_left a b)
    have hbe : b ∈ t := hE b (Sym2.mem_mk_right a b)
    have hab : a ≠ b := G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp
      ((SimpleGraph.mem_edgeFinset (G := G)).mp (h.1 he)))
    have hadj := ht.isClique hae hbe hab
    rw [SimpleGraph.deleteEdges_adj] at hadj
    exact absurd (Finset.mem_coe.mpr he) hadj.2

/-! ## The book graph -/

/-- Adjacency in the book over the core `C`: the hubs `inr false` and `inr true` are adjacent and
both joined to every vertex of `C`, and the core `C` supplies the remaining edges. -/
def bookAdj (C : SimpleGraph V) : (V ⊕ Bool) → (V ⊕ Bool) → Prop
  | inl x, inl y => C.Adj x y
  | inl _, inr _ => True
  | inr _, inl _ => True
  | inr i, inr j => i ≠ j

/-- The book over the core `C`. -/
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

/-- The edge joining the two hubs. -/
def hubEdge : Sym2 (V ⊕ Bool) := s(inr false, inr true)

/-- The spoke from hub `i` to the core vertex `x`. -/
def spoke (i : Bool) (x : V) : Sym2 (V ⊕ Bool) := s(inr i, inl x)

/-- The lift of a core edge to the book. -/
def coreEdge (e : Sym2 V) : Sym2 (V ⊕ Bool) := e.map (Function.Embedding.inl)

omit [Fintype V] [DecidableEq V] in
theorem book_adj_core (C : SimpleGraph V) {x y : V} : (book C).Adj (inl x) (inl y) ↔ C.Adj x y :=
  Iff.rfl

omit [DecidableEq V] in
theorem book_mem_edgeFinset {C : SimpleGraph V} {p q : V ⊕ Bool} (h : (book C).Adj p q) :
    s(p, q) ∈ (book C).edgeFinset :=
  SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (book C)).mpr h)

omit [DecidableEq V] in
theorem hubEdge_mem (C : SimpleGraph V) : hubEdge ∈ (book C).edgeFinset := by
  rw [hubEdge]
  exact book_mem_edgeFinset (by simp [book, bookAdj])

omit [DecidableEq V] in
theorem spoke_mem (C : SimpleGraph V) (i : Bool) (x : V) : spoke i x ∈ (book C).edgeFinset := by
  rw [spoke]
  exact book_mem_edgeFinset (by simp [book, bookAdj])

omit [DecidableEq V] in
theorem coreEdge_mem (C : SimpleGraph V) {e : Sym2 V} :
    coreEdge e ∈ (book C).edgeFinset ↔ e ∈ C.edgeFinset := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [coreEdge, Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    exact Iff.trans (SimpleGraph.mem_edgeSet (book C)) (Iff.symm (SimpleGraph.mem_edgeSet C))

omit [Fintype V] [DecidableEq V] in
/-- Membership in the lift of a core edge. -/
theorem mem_map_inl {e : Sym2 V} {p : V ⊕ Bool} :
    p ∈ e.map (Function.Embedding.inl) ↔ ∃ x : V, x ∈ e ∧ inl x = p := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [Sym2.map_mk]
    simp only [Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr rfl, rfl⟩
    · rintro ⟨x, hx, hxp⟩
      rcases hx with rfl | rfl
      · exact Or.inl hxp.symm
      · exact Or.inr hxp.symm

omit [Fintype V] [DecidableEq V] in
theorem mem_coreEdge {e : Sym2 V} {p : V ⊕ Bool} :
    p ∈ coreEdge e ↔ ∃ x : V, x ∈ e ∧ inl x = p := mem_map_inl

omit [Fintype V] in
theorem toFinset_map_inl (a b : V) :
    ((s(a, b)).map (Function.Embedding.inl)).toFinset = ({inl a, inl b} : Finset (V ⊕ Bool)) := by
  ext x
  rw [Sym2.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, mem_map_inl]
  constructor
  · rintro ⟨x', hx', rfl⟩
    rcases Sym2.mem_iff.mp hx' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, mem_l, rfl⟩
    · exact ⟨b, mem_r, rfl⟩

/-! ## The cover of the book -/

/-- The book cover induced by a 2-cover `(S, F)` of the core. -/
noncomputable def bookCover (S : Finset V) (F : Finset (Sym2 V)) : Finset (Sym2 (V ⊕ Bool)) :=
  insert hubEdge ((S.image (spoke false)) ∪ (S.image (spoke true)) ∪ F.image coreEdge)

theorem bookCover_mem (C : SimpleGraph V) {S : Finset V} {F : Finset (Sym2 V)}
    (hF : F ⊆ C.edgeFinset) : bookCover S F ⊆ (book C).edgeFinset := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl | h
  · exact hubEdge_mem C
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
        exact spoke_mem C false x
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
        exact spoke_mem C true x
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
      exact (coreEdge_mem C).mpr (hF hg)

omit [Fintype V] in
theorem bookCover_card (S : Finset V) (F : Finset (Sym2 V)) :
    (bookCover S F).card ≤ 1 + 2 * S.card + F.card := by
  unfold bookCover
  refine le_trans (Finset.card_insert_le _ _) ?_
  have h1 := Finset.card_union_le ((S.image (spoke false)) ∪ S.image (spoke true)) (F.image coreEdge)
  have h2 := Finset.card_union_le (S.image (spoke false)) (S.image (spoke true))
  have h3 := Finset.card_image_le (s := S) (f := spoke false)
  have h4 := Finset.card_image_le (s := S) (f := spoke true)
  have h5 := Finset.card_image_le (s := F) (f := coreEdge)
  omega

omit [Fintype V] [DecidableEq V] in
theorem exists_core_of_not_hub {p : V ⊕ Bool} (h0 : p ≠ inr false) (h1 : p ≠ inr true) :
    ∃ x : V, inl x = p := by
  cases p with
  | inl x => exact ⟨x, rfl⟩
  | inr i =>
    cases i with
    | false => exact absurd rfl h0
    | true => exact absurd rfl h1

/-- Every triangle of the book over a triangle-free core is met by the book cover. -/
theorem bookCover_meets (C : SimpleGraph V) (hC : C.CliqueFree 3) {S : Finset V} {F : Finset (Sym2 V)}
    (hcov : Is2Cover C S F) {t : Finset (V ⊕ Bool)} (ht : IsTriangle (book C) t) :
    ∃ e ∈ bookCover S F, EdgeIn e t := by
  obtain ⟨hcard, hadj⟩ := ht
  -- the case of a single hub `inr i`
  have key : ∀ i : Bool, (inr i) ∈ t → (inr (!i)) ∉ t → ∃ e ∈ bookCover S F, EdgeIn e t := by
    intro i hi hi'
    obtain ⟨x, y, hxy, hrest⟩ := Finset.card_eq_two.mp (by
      rw [Finset.card_erase_of_mem hi]; omega)
    have hxer : x ∈ t.erase (inr i) := by rw [hrest]; exact Finset.mem_insert_self x {y}
    have hyer : y ∈ t.erase (inr i) := by
      rw [hrest]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hxt : x ∈ t := Finset.mem_of_mem_erase hxer
    have hyt : y ∈ t := Finset.mem_of_mem_erase hyer
    have hxni : x ≠ inr i := (Finset.mem_erase.mp hxer).1
    have hyni : y ≠ inr i := (Finset.mem_erase.mp hyer).1
    have hxj : x ≠ inr (!i) := fun h => hi' (h ▸ hxt)
    have hyj : y ≠ inr (!i) := fun h => hi' (h ▸ hyt)
    -- `x` and `y` are core vertices
    obtain ⟨x₀, rfl⟩ := exists_core_of_not_hub
      (by cases i with
        | false => exact hxni
        | true => exact hxj)
      (by cases i with
        | false => exact hxj
        | true => exact hxni)
    obtain ⟨y₀, rfl⟩ := exists_core_of_not_hub
      (by cases i with
        | false => exact hyni
        | true => exact hyj)
      (by cases i with
        | false => exact hyj
        | true => exact hyni)
    have hadjxy : C.Adj x₀ y₀ := (book_adj_core C).mp (hadj _ hxt _ hyt hxy)
    have hmem : s(x₀, y₀) ∈ C.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hadjxy)
    rcases hcov.covers s(x₀, y₀) hmem with ⟨v, hv, hvS⟩ | hvF
    · -- a spoke at `v`
      have hvt : inl v ∈ t := by
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hxt
        · exact hyt
      refine ⟨spoke i v, ?_, ?_⟩
      · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
        cases i with
        | false => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvS, rfl⟩)
        | true => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvS, rfl⟩)
      · intro w hw
        rw [spoke] at hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hi
        · exact hvt
    · refine ⟨coreEdge s(x₀, y₀), ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨_, hvF, rfl⟩))
      · intro w hw
        rw [mem_coreEdge] at hw
        obtain ⟨z, hz, hzw⟩ := hw
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hzw ▸ hxt
        · exact hzw ▸ hyt
  by_cases hboth : inr false ∈ t ∧ inr true ∈ t
  · refine ⟨hubEdge, Finset.mem_insert_self _ _, ?_⟩
    intro w hw
    rw [hubEdge] at hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hboth.1
    · exact hboth.2
  by_cases h0 : inr false ∈ t
  · have h1 : inr (!false) ∉ t := fun hh => hboth ⟨h0, hh⟩
    exact key false h0 h1
  by_cases h1 : inr true ∈ t
  · have h0' : inr (!true) ∉ t := fun hh => hboth ⟨hh, h1⟩
    exact key true h1 h0'
  -- no hub: three core vertices forming a triangle in `C`
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hmemx : x ∈ ({x, y, z} : Finset (V ⊕ Bool)) := Finset.mem_insert_self _ _
  have hmemy : y ∈ ({x, y, z} : Finset (V ⊕ Bool)) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmemz : z ∈ ({x, y, z} : Finset (V ⊕ Bool)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨x₀, rfl⟩ := exists_core_of_not_hub (fun h => h0 (h ▸ hmemx)) (fun h => h1 (h ▸ hmemx))
  obtain ⟨y₀, rfl⟩ := exists_core_of_not_hub (fun h => h0 (h ▸ hmemy)) (fun h => h1 (h ▸ hmemy))
  obtain ⟨z₀, rfl⟩ := exists_core_of_not_hub (fun h => h0 (h ▸ hmemz)) (fun h => h1 (h ▸ hmemz))
  have hA1 : C.Adj x₀ y₀ := (book_adj_core C).mp (hadj _ hmemx _ hmemy hxy)
  have hA2 : C.Adj x₀ z₀ := (book_adj_core C).mp (hadj _ hmemx _ hmemz hxz)
  have hA3 : C.Adj y₀ z₀ := (book_adj_core C).mp (hadj _ hmemy _ hmemz hyz)
  exact (hC {x₀, y₀, z₀} (SimpleGraph.is3Clique_iff.mpr ⟨x₀, y₀, z₀, hA1, hA2, hA3, rfl⟩)).elim

/-! ## The packing of the book -/

/-- The hub triangle over the core edge `e` at hub `i`. -/
noncomputable def hubTri (i : Bool) (e : Sym2 V) : Finset (V ⊕ Bool) :=
  insert (inr i) (e.map (Function.Embedding.inl)).toFinset

omit [Fintype V] in
theorem mem_hubTri {i : Bool} {e : Sym2 V} {p : V ⊕ Bool} :
    p ∈ hubTri i e ↔ p = inr i ∨ ∃ x : V, x ∈ e ∧ inl x = p := by
  unfold hubTri
  rw [Finset.mem_insert, Sym2.mem_toFinset, mem_map_inl]

omit [Fintype V] in
theorem hubTri_eq (i : Bool) (a b : V) :
    hubTri i s(a, b) = ({inr i, inl a, inl b} : Finset (V ⊕ Bool)) := by
  unfold hubTri
  rw [toFinset_map_inl]

theorem isNClique_hubTri (C : SimpleGraph V) {e : Sym2 V} (he : e ∈ C.edgeFinset) (i : Bool) :
    (book C).IsNClique 3 (hubTri i e) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : a ≠ b := C.ne_of_adj ((SimpleGraph.mem_edgeSet C).mp
      ((SimpleGraph.mem_edgeFinset (G := C)).mp he))
    have hadj : C.Adj a b :=
      (SimpleGraph.mem_edgeSet C).mp ((SimpleGraph.mem_edgeFinset (G := C)).mp he)
    rw [hubTri_eq]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · trivial
      · trivial
      · trivial
      · exact absurd rfl hxy
      · exact hadj
      · trivial
      · exact SimpleGraph.Adj.symm hadj
      · exact absurd rfl hxy
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp [hab]),
        Finset.card_singleton]

theorem pair_eq_pair' {α : Type v} [DecidableEq α] {a b c d : α}
    (h : ({a, b} : Finset α) = {c, d}) : a = c ∧ b = d ∨ a = d ∧ b = c := by
  have hac : a = c ∨ a = d := by
    have hm : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hbd : b = c ∨ b = d := by
    have hm : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hca : c = a ∨ c = b := by
    have hm : c ∈ ({a, b} : Finset α) := h.symm ▸ Finset.mem_insert_self c {d}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hdb : d = a ∨ d = b := by
    have hm : d ∈ ({a, b} : Finset α) := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  by_cases hac' : a = c
  · refine Or.inl ⟨hac', ?_⟩
    rcases hbd with hbd | hbd
    · have hdb' : d = b := hdb.elim (fun hh => hh.trans (hac'.trans hbd.symm)) id
      exact hdb'.symm
    · exact hbd
  · rcases hac with hac1 | hac1
    · exact absurd hac1 hac'
    · refine Or.inr ⟨hac1, ?_⟩
      rcases hbd with hbd | hbd
      · exact hbd
      · have hba : b = a := hbd.trans hac1.symm
        exact hca.elim (fun hh => hba.trans hh.symm) (fun hh => hh.symm)

omit [Fintype V] in
theorem hubTri_inj (i : Bool) {e e' : Sym2 V} (h : hubTri i e = hubTri i e') : e = e' := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction e' using Sym2.inductionOn with
    | _ a' b' =>
      rw [hubTri_eq, hubTri_eq] at h
      have hset : ({inl a, inl b} : Finset (V ⊕ Bool)) = {inl a', inl b'} := by
        ext x
        by_cases hxi : x = inr i
        · simp [hxi]
        · have h1 : (x ∈ insert (inr i) ({inl a, inl b} : Finset (V ⊕ Bool))) ↔
            x ∈ ({inl a, inl b} : Finset (V ⊕ Bool)) := by
            simp only [Finset.mem_insert, hxi, false_or]
          have h2 : (x ∈ insert (inr i) ({inl a', inl b'} : Finset (V ⊕ Bool))) ↔
            x ∈ ({inl a', inl b'} : Finset (V ⊕ Bool)) := by
            simp only [Finset.mem_insert, hxi, false_or]
          rw [← h1, ← h2, h]
      rcases pair_eq_pair' hset with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Sum.inl.inj h1, Sum.inl.inj h2]
      · rw [Sum.inl.inj h1, Sum.inl.inj h2]
        exact (Sym2.eq_swap (a := a') (b := b')).symm

omit [Fintype V] in
/-- Hub triangles over distinct edges share at most one vertex when the hubs differ or the edges
have no common vertex. -/
theorem hubTri_pairwise {i j : Bool} {e e' : Sym2 V} (hne : e ≠ e')
    (h : i ≠ j ∨ ∀ x ∈ e, ∀ y ∈ e', x ≠ y) : ((hubTri i e) ∩ (hubTri j e')).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  obtain ⟨hp, hp'⟩ := Finset.mem_inter.mp hp
  obtain ⟨hq, hq'⟩ := Finset.mem_inter.mp hq
  rw [mem_hubTri] at hp hq hp' hq'
  rcases hp with rfl | ⟨x, hx, rfl⟩ <;> rcases hq with rfl | ⟨y, hy, rfl⟩
  · rfl
  · simp only [Sum.inl_ne_inr, and_false, exists_false, false_or, or_false] at hp' hq'
    have hij : i = j := Sum.inr.inj hp'
    obtain ⟨y', hy', hyy'⟩ := hq'
    rcases h with hij' | hd
    · exact absurd hij hij'
    · exact absurd (Sum.inl.inj hyy').symm (hd _ hy _ hy')
  · simp only [Sum.inl_ne_inr, and_false, exists_false, false_or, or_false] at hp' hq'
    have hij : i = j := Sum.inr.inj hq'
    obtain ⟨x', hx', hxx'⟩ := hp'
    rcases h with hij' | hd
    · exact absurd hij hij'
    · exact absurd (Sum.inl.inj hxx').symm (hd x hx x' hx')
  · simp only [Sum.inl_ne_inr, false_or] at hp' hq'
    by_cases hxy : x = y
    · exact congrArg _ hxy
    · exfalso
      obtain ⟨x', hx', hxx'⟩ := hp'
      obtain ⟨y', hy', hyy'⟩ := hq'
      apply hne
      have h1 : s(x, y) = e := eq_of_mem_mem hx hy hxy
      have h2 : s(x', y') = e' := eq_of_mem_mem hx' hy'
        (by rw [Sum.inl.inj hxx', Sum.inl.inj hyy']; exact hxy)
      rw [← h1, ← h2, Sum.inl.inj hxx', Sum.inl.inj hyy']

/-- The book packing induced by a splitting of a 2-matching into two matchings. -/
noncomputable def bookPacking (red blue : Finset (Sym2 V)) : Finset (Finset (V ⊕ Bool)) :=
  red.image (hubTri false) ∪ blue.image (hubTri true)

theorem isTrianglePacking_bookPacking (C : SimpleGraph V) {red blue : Finset (Sym2 V)}
    (hred : IsMatchingEdges red) (hblue : IsMatchingEdges blue) (hdisj : Disjoint red blue)
    (hsub : red ⊆ C.edgeFinset) (hsub' : blue ⊆ C.edgeFinset) :
    (book C).IsTrianglePacking (bookPacking red blue) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact isNClique_hubTri C (hsub he) false
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact isNClique_hubTri C (hsub' he) true
  · intro s hs t ht hne
    have hget : ∀ w ∈ bookPacking red blue,
        (∃ e ∈ red, hubTri false e = w) ∨ (∃ e ∈ blue, hubTri true e = w) := by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · exact Or.inl (Finset.mem_image.mp h)
      · exact Or.inr (Finset.mem_image.mp h)
    obtain ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ := hget s (Finset.mem_coe.mp hs)
    · obtain ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩ := hget t (Finset.mem_coe.mp ht)
      · refine hubTri_pairwise (fun hEq => hne (by rw [hEq])) (Or.inr ?_)
        intro x hx y hy hxy
        exact hred e he e' he' (fun hEq => hne (by rw [hEq])) x hx (hxy.symm ▸ hy)
      · refine hubTri_pairwise
          (fun hEq => (Finset.disjoint_left.mp hdisj) he
            (Eq.mp (congrArg (fun w => w ∈ blue) hEq.symm) he'))
          (Or.inl (by decide))
    · obtain ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩ := hget t (Finset.mem_coe.mp ht)
      · refine hubTri_pairwise
          (fun hEq => (Finset.disjoint_right.mp hdisj) he
            (Eq.mp (congrArg (fun w => w ∈ red) hEq.symm) he'))
          (Or.inl (by decide))
      · refine hubTri_pairwise (fun hEq => hne (by rw [hEq])) (Or.inr ?_)
        intro x hx y hy hxy
        exact hblue e he e' he' (fun hEq => hne (by rw [hEq])) x hx (hxy.symm ▸ hy)

omit [Fintype V] in
theorem bookPacking_card {red blue : Finset (Sym2 V)} :
    (bookPacking red blue).card = red.card + blue.card := by
  have hdisj' : Disjoint (red.image (hubTri false)) (blue.image (hubTri true)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨e', _, hEq⟩ := Finset.mem_image.mp ht'
    have hm : inr false ∈ hubTri true e' := by rw [hEq]; exact Finset.mem_insert_self _ _
    rw [mem_hubTri] at hm
    rcases hm with hc | ⟨_, _, hc⟩
    · exact absurd (Sum.inr.inj hc) (by decide)
    · exact absurd hc (by simp)
  rw [bookPacking, Finset.card_union_of_disjoint hdisj',
    Finset.card_image_of_injective _ (fun _ _ h => hubTri_inj false h),
    Finset.card_image_of_injective _ (fun _ _ h => hubTri_inj true h)]

/-! ## The Book Lemma -/

/-- The book cover produced by the proof, bounded by twice any packing bound. -/
theorem book_cover_le (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty)
    {k : ℕ} (hk : ∀ T, (book C).IsTrianglePacking T → T.card ≤ k) :
    ∃ X : Finset (Sym2 (V ⊕ Bool)), IsTriangleCover (book C) X ∧ X.card ≤ 2 * k := by
  obtain ⟨M, hM, hcard⟩ := beta_spec C
  obtain ⟨h2, red, blue, hred, hblue, hdisj, hunion⟩ := hM
  obtain ⟨S, F, hcov, hfc⟩ := f_spec C
  have hbi := book_inequality_thm (G := C) hne
  rw [hfc, ← hcard] at hbi
  -- the core has an edge, so the maximum 2-matching is nonempty
  have hpos : 0 < M.card := by
    obtain ⟨e, he⟩ := hne
    have h1 : Even2Matching C {e} :=
      ⟨⟨Finset.subset_iff.mpr (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact he), fun v =>
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)⟩,
        {e}, ∅, by simp [IsMatchingEdges], isMatchingEdges_empty, by simp, by simp⟩
    have hb := le_beta h1
    rw [Finset.card_singleton, ← hcard] at hb
    exact hb
  have hsub : red ⊆ C.edgeFinset := fun e he => h2.subset (by rw [← hunion]; exact Finset.mem_union_left _ he)
  have hsub' : blue ⊆ C.edgeFinset := fun e he => h2.subset (by rw [← hunion]; exact Finset.mem_union_right _ he)
  have hMu : M.card = red.card + blue.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hk' : M.card ≤ k := by
    have hk0 := hk _ (isTrianglePacking_bookPacking C hred hblue hdisj hsub hsub')
    rw [bookPacking_card, ← hMu] at hk0
    exact hk0
  refine ⟨bookCover S F, ⟨bookCover_mem C hcov.sub,
    fun t ht => bookCover_meets C hC hcov ht⟩, ?_⟩
  refine le_trans (bookCover_card S F) ?_
  have h1 : 2 * S.card + F.card + 1 ≤ 2 * M.card := by omega
  have h2 : 2 * M.card ≤ 2 * k := by omega
  omega

/-- **Book Lemma.**  For every triangle-free graph `C` with at least one edge, the book over `C`
satisfies Tuza's inequality `tau ≤ 2 * nu`. -/
theorem book_lemma_thm (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty) :
    tau (book C) ≤ 2 * nu (book C) := by
  obtain ⟨X, hX, hcard⟩ := book_cover_le C hC hne (fun T hT => le_nu hT)
  exact le_trans (tau_le hX) hcard

/-- **The upstream shape.**  The statement of `Erdos167.erdos_167` holds for every book over a
triangle-free core with at least one edge. -/
theorem book_erdos_167_thm (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty)
    (k : ℕ) (hk : ∀ T, (book C).IsTrianglePacking T → T.card ≤ k) :
    (book C).CanBeMadeTriangleFree (2 * k) := by
  obtain ⟨X, hX, hcard⟩ := book_cover_le C hC hne hk
  exact canBeMadeTriangleFree_of_cover hX hcard

end Book167

end
