module

public import BookCore

/-!
# The Book Inequality

For every finite simple graph `G` with at least one edge, `f G ≤ 2 * beta G - 1`, where `beta G` is
the maximum size of a 2-matching without odd cycles and `f G` the minimum cost of a 2-cover.

The proof follows a maximum odd-cycle-free 2-matching `M`.  Let `V₁` be the vertices of
`M`-degree one and `V₂` those of degree two.

* If `|V₁| ≥ 2`, take `S = V₂` and let `F` be the edges of `G` both of whose endpoints have
  `M`-degree at most one.  Maximality of `M` forces every edge of `F` to join two vertices of
  `V₁` lying in the same component of `(V, M)` (otherwise `M ∪ {e}` would be a larger
  odd-cycle-free 2-matching), and a component contains at most two vertices of degree one, so
  `F` is a matching inside `V₁` and `2 * |F| ≤ |V₁|`.  The cover `(V₂, F)` costs
  `2 * |V₂| + |F| ≤ 2 * |M| - 1`.
* If `|V₁| = 0` (the parity `2 * |M| = 2 * |V₂| + |V₁|` rules out `|V₁| = 1`), then either some
  edge of `G` joins a vertex of degree zero to a vertex of degree two — swap that edge into `M`,
  keeping it maximum, and the first case applies to the new `M` — or every edge of `G` has both
  endpoints of degree two, and for any edge `xy` of `M` the cover `(V₂ ∖ {x, y}, {xy})` costs
  `2 * |M| - 3`.
-/

@[expose] public section

namespace Book167

open Classical SimpleGraph Relation Sum

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Auxiliary lemmas -/

/-- The set of vertices of `M`-degree exactly `i`. -/
def degSet (M : Finset (Sym2 V)) (i : ℕ) : Finset V := Finset.univ.filter (fun a => deg M a = i)

theorem mem_degSet {M : Finset (Sym2 V)} {i : ℕ} {a : V} : a ∈ degSet M i ↔ deg M a = i := by
  simp [degSet]

omit [Fintype V] in
theorem exists_edge_of_deg_pos {M : Finset (Sym2 V)} {v : V} (h : 0 < deg M v) : ∃ e ∈ M, v ∈ e := by
  unfold deg at h
  rw [Finset.card_pos] at h
  obtain ⟨e, he⟩ := h
  exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

omit [DecidableEq V] in
/-- An edge has an endpoint different from any given endpoint. -/
theorem exists_mem_ne {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeFinset) {w : V} (hw : w ∈ e) :
    ∃ z ∈ e, z ≠ w := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : a ≠ b := G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp
      ((SimpleGraph.mem_edgeFinset (G := G)).mp he))
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact ⟨b, mem_r, fun h => hab h.symm⟩
    · exact ⟨a, mem_l, fun h => hab h⟩

omit [Fintype V] in
theorem not_mem_of_deg_zero {M : Finset (Sym2 V)} {v : V} (h : deg M v = 0) {e : Sym2 V}
    (he : e ∈ M) : v ∉ e := fun hv => by
  have := deg_pos_of_mem he hv
  omega

/-- The endpoints of an edge, as a finite set. -/
noncomputable def endps (e : Sym2 V) : Finset V := Finset.univ.filter (fun a => a ∈ e)

theorem mem_endps {e : Sym2 V} {a : V} : a ∈ endps e ↔ a ∈ e := by
  simp [endps]

theorem endps_card {a b : V} (hab : a ≠ b) : (endps s(a, b)).card = 2 := by
  unfold endps
  have hf : Finset.univ.filter (fun c => c ∈ s(a, b)) = {a, b} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro (rfl | rfl); exacts [⟨Finset.mem_univ _, Or.inl rfl⟩, ⟨Finset.mem_univ _, Or.inr rfl⟩]
  rw [hf, Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]

/-- Maximality: no edge joins two vertices of degree at most one lying in different components. -/
theorem no_augment {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : Even2Matching G M)
    (hmax : M.card = beta G) {e : Sym2 V} (he : e ∈ G.edgeFinset) {w z : V} (hw : w ∈ e)
    (hz : z ∈ e) (hwz : w ≠ z) (hw1 : deg M w ≤ 1) (hz1 : deg M z ≤ 1)
    (hr : ¬ (edgeGraph M).Reachable w z) : False := by
  have heq : s(w, z) = e := eq_of_mem_mem hw hz hwz
  have heM : s(w, z) ∉ M := fun hm => hr (reach_of_mem hm hwz)
  have haug := even2_augment hM hwz hw1 hz1 hr (heq ▸ he)
  have := le_beta haug
  rw [Finset.card_insert_of_notMem heM, hmax] at this
  omega

omit [Fintype V] [DecidableEq V] in
theorem isMatchingEdges_subset {P Q : Finset (Sym2 V)} (hPQ : P ⊆ Q) (hQ : IsMatchingEdges Q) :
    IsMatchingEdges P := fun e he e' he' hne v hv hv' => hQ e (hPQ he) e' (hPQ he') hne v hv hv'

omit [Fintype V] in
/-- Replace the edge `e₀` of a colour class by a new edge `e₁`. -/
theorem swap_colouring {M : Finset (Sym2 V)} {A B : Finset (Sym2 V)} (hA : IsMatchingEdges A)
    (_hB : IsMatchingEdges B) (hd : Disjoint A B) (hu : A ∪ B = M) {e₀ e₁ : Sym2 V}
    (he₀ : e₀ ∈ A) (he₁ : e₁ ∉ M) (hfree : ∀ v ∈ e₁, ∀ e' ∈ A.erase e₀, v ∉ e') :
    IsMatchingEdges (insert e₁ (A.erase e₀)) ∧ Disjoint (insert e₁ (A.erase e₀)) B ∧
      insert e₁ (A.erase e₀) ∪ B = insert e₁ (M.erase e₀) := by
  have hsubA : A ⊆ M := by rw [← hu]; exact Finset.subset_union_left
  have hsubB : B ⊆ M := by rw [← hu]; exact Finset.subset_union_right
  refine ⟨isMatchingEdges_insert (isMatchingEdges_subset (Finset.erase_subset _ _) hA) hfree, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e he he'
    rcases Finset.mem_insert.mp he with rfl | h
    · exact he₁ (hsubB he')
    · exact (Finset.disjoint_left.mp hd) ((Finset.erase_subset _ _) h) he'
  · have hEq : (A.erase e₀) ∪ B = (A ∪ B).erase e₀ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨hne, h⟩ | h)
        · exact ⟨hne, Or.inl h⟩
        · exact ⟨fun hEq => (Finset.disjoint_left.mp hd he₀) (hEq ▸ h), Or.inr h⟩
      · rintro ⟨hne, (h | h)⟩
        · exact Or.inl ⟨hne, h⟩
        · exact Or.inr h
    rw [Finset.insert_union, hEq, hu]

/-- Swap an edge of `M` for a new edge, keeping a 2-matching without odd cycles. -/
theorem even2_swap {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : Even2Matching G M)
    {e₀ e₁ : Sym2 V} (he₀ : e₀ ∈ M) (he₁ : e₁ ∈ G.edgeFinset) (he₁M : e₁ ∉ M)
    (hclass : ∀ v ∈ e₁, v ∈ e₀ ∨ deg M v = 0) : Even2Matching G (insert e₁ (M.erase e₀)) := by
  obtain ⟨h2, A, B, hA, hB, hd, hu⟩ := hM
  have hsubA : A ⊆ M := by rw [← hu]; exact Finset.subset_union_left
  have hsubB : B ⊆ M := by rw [← hu]; exact Finset.subset_union_right
  -- the new edge meets no edge of the class of `e₀` other than `e₀` itself
  have key : ∀ C : Finset (Sym2 V), IsMatchingEdges C → C ⊆ M → e₀ ∈ C →
      ∀ v ∈ e₁, ∀ e' ∈ C.erase e₀, v ∉ e' := by
    intro C hC hCsub he0C v hv e' he' hv'
    have he'M : e' ∈ M := hCsub ((Finset.erase_subset _ _) he')
    have hne : e' ≠ e₀ := (Finset.mem_erase.mp he').1
    rcases hclass v hv with hv0 | hv0
    · exact hC e' ((Finset.erase_subset _ _) he') e₀ he0C hne v hv' hv0
    · exact absurd hv' (not_mem_of_deg_zero hv0 he'M)
  have hnotMem : e₁ ∉ M.erase e₀ := fun h => he₁M ((Finset.mem_erase.mp h).2)
  have hsubNew : insert e₁ (M.erase e₀) ⊆ G.edgeFinset :=
    Finset.insert_subset he₁ ((Finset.erase_subset e₀ M).trans h2.subset)
  have hdegNew : ∀ v : V, deg (insert e₁ (M.erase e₀)) v ≤ 2 := by
    intro v
    rw [deg_insert hnotMem, deg_erase he₀]
    by_cases hv1 : v ∈ e₁
    · rw [ite_eq_left hv1]
      rcases hclass v hv1 with hv0 | hv0
      · rw [ite_eq_left hv0]
        have := h2.deg_le_two v
        omega
      · rw [ite_eq_right (fun h => not_mem_of_deg_zero hv0 he₀ h)]
        omega
    · rw [ite_eq_right hv1]
      have := h2.deg_le_two v
      split <;> omega
  rcases Finset.mem_union.mp (by rw [hu]; exact he₀) with h0 | h0
  · obtain ⟨hm, hd', hu'⟩ := swap_colouring hA hB hd hu h0 he₁M (key A hA hsubA h0)
    exact ⟨⟨hsubNew, hdegNew⟩, insert e₁ (A.erase e₀), B, hm, hB, hd', hu'⟩
  · obtain ⟨hm, hd', hu'⟩ := swap_colouring hB hA hd.symm (Finset.union_comm B A ▸ hu) h0 he₁M
      (key B hB hsubB h0)
    exact ⟨⟨hsubNew, hdegNew⟩, A, insert e₁ (B.erase e₀), hA, hm, Disjoint.symm hd',
      by rw [Finset.union_comm]; exact hu'⟩

/-- Handshaking: twice the number of edges is twice the number of degree-two vertices plus the
number of degree-one vertices. -/
theorem handshake {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : Is2Matching G M) :
    2 * M.card = 2 * (degSet M 2).card + (degSet M 1).card := by
  have h1 := sum_deg_closed G hM.subset Finset.univ (fun e he a b ha hb hab haK => Finset.mem_univ _)
  have hinK : inK M Finset.univ = M := by
    ext e
    simp [inK, within]
  rw [hinK] at h1
  have hsplit : ∀ a : V, deg M a = (if deg M a = 1 then (1 : ℕ) else 0)
      + (if deg M a = 2 then 2 else 0) := by
    intro a
    have hle := hM.deg_le_two a
    split <;> split <;> rename_i hc1 hc2 <;> omega
  rw [Finset.sum_congr rfl (fun a _ => hsplit a), Finset.sum_add_distrib] at h1
  have hc1 : (∑ a ∈ Finset.univ, (if deg M a = 1 then (1 : ℕ) else 0)) = (degSet M 1).card :=
    (Finset.card_filter _ _).symm
  have hc2 : (∑ a ∈ Finset.univ, (if deg M a = 2 then (2 : ℕ) else 0)) = 2 * (degSet M 2).card := by
    have hpt : ∀ a ∈ Finset.univ, (if deg M a = 2 then (2 : ℕ) else 0)
        = 2 * (if deg M a = 2 then 1 else 0) := by
      intro a _
      split <;> rename_i hc <;> omega
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    congr 1
    exact (Finset.card_filter _ _).symm
  rw [hc1, hc2] at h1
  omega

/-! ## Case one: at least two vertices of degree one -/

theorem case_one {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : Even2Matching G M)
    (hmax : M.card = beta G) (h : 2 ≤ (degSet M 1).card) : f G ≤ 2 * M.card - 1 := by
  have hsub := hM.1.subset
  have hsumall := handshake hM.1
  set F := G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1) with hF
  -- every endpoint of an edge of F has degree one
  have hdeg1 : ∀ e ∈ F, ∀ w ∈ e, deg M w = 1 := by
    intro e he w hw
    have hw1 : deg M w ≤ 1 := (Finset.mem_filter.mp he).2 w hw
    by_contra h0
    have hw0 : deg M w = 0 := by omega
    obtain ⟨z, hz, hzw⟩ := exists_mem_ne (Finset.filter_subset _ _ he) hw
    exact no_augment hM hmax (Finset.filter_subset _ _ he) hw hz hzw.symm hw1
      ((Finset.mem_filter.mp he).2 z hz) (not_reach_of_deg_zero hzw.symm hw0)
  -- the endpoints of an edge of F lie in the same component
  have hreachF : ∀ e ∈ F, ∀ w z : V, w ∈ e → z ∈ e → w ≠ z → (edgeGraph M).Reachable w z := by
    intro e he w z hw hz hwz
    by_contra hr
    exact no_augment hM hmax (Finset.filter_subset _ _ he) hw hz hwz
      ((Finset.mem_filter.mp he).2 w hw) ((Finset.mem_filter.mp he).2 z hz) hr
  -- three degree-one vertices in one component are impossible
  have key : ∀ w p q : V, deg M w = 1 → deg M p = 1 → deg M q = 1 → w ≠ p → w ≠ q → p ≠ q →
      (edgeGraph M).Reachable w p → (edgeGraph M).Reachable w q → False := by
    intro w p q hw hp hq hwp hwq hpq r1 r2
    have hsub3 : {w, p, q} ⊆ (comp M w).filter (fun a => deg M a = 1) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨mem_comp.mpr (SimpleGraph.Reachable.refl c), hw⟩
      · exact Finset.mem_filter.mpr ⟨mem_comp.mpr r1, hp⟩
      · exact Finset.mem_filter.mpr ⟨mem_comp.mpr r2, hq⟩
    have hcard := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem (by simp [hwp, hwq]), Finset.card_insert_of_notMem (by simp [hpq]),
      Finset.card_singleton] at hcard
    have := comp_degOne_le_two hM.1 w
    omega
  -- F is a matching
  have hmatch : ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ w ∈ e, w ∉ e' := by
    intro e he e' he' hne w hw hw'
    obtain ⟨p, hp, hwp⟩ := exists_mem_ne (Finset.filter_subset _ _ he) hw
    obtain ⟨q, hq, hwq⟩ := exists_mem_ne (Finset.filter_subset _ _ he') hw'
    refine key w p q (hdeg1 e he w hw) (hdeg1 e he p hp) (hdeg1 e' he' q hq) hwp.symm hwq.symm ?_
      (hreachF e he w p hw hp hwp.symm) (hreachF e' he' w q hw' hq hwq.symm)
    intro hpq
    apply hne
    have h1 : s(w, p) = e := eq_of_mem_mem hw hp hwp.symm
    have h2 : s(w, q) = e' := eq_of_mem_mem hw' hq hwq.symm
    rw [← h1, ← h2, hpq]
  -- hence 2 * |F| ≤ |V₁|
  have hFcard : 2 * F.card ≤ (degSet M 1).card := by
    have hbi : F.biUnion endps ⊆ degSet M 1 := by
      intro a ha
      obtain ⟨e, he, ha'⟩ := Finset.mem_biUnion.mp ha
      exact mem_degSet.mpr (hdeg1 e he a (mem_endps.mp ha'))
    have hcard := Finset.card_le_card hbi
    have hpt : ∀ e ∈ F, (endps e).card = 2 := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ a b => exact endps_card (G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp
          ((SimpleGraph.mem_edgeFinset (G := G)).mp (Finset.filter_subset _ _ he))))
    have hsum2 : (∑ e ∈ F, (endps e).card) = 2 * F.card := by
      rw [Finset.sum_congr rfl hpt]
      simp
      omega
    rw [Finset.card_biUnion] at hcard
    · rw [hsum2] at hcard
      exact hcard
    · intro e he e' he' hne
      show Disjoint (endps e) (endps e')
      rw [Finset.disjoint_left]
      intro a ha ha'
      exact hmatch e (Finset.mem_coe.mp he) e' (Finset.mem_coe.mp he') hne a
        (mem_endps.mp ha) (mem_endps.mp ha')
  -- the cover
  have hcover : Is2Cover G (degSet M 2) F := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro e he
    by_cases hex : ∃ a ∈ e, a ∈ degSet M 2
    · exact Or.inl hex
    · refine Or.inr (Finset.mem_filter.mpr ⟨he, ?_⟩)
      intro a ha
      have h1 : deg M a ≠ 2 := fun h2 => hex ⟨a, ha, mem_degSet.mpr h2⟩
      have := hM.1.deg_le_two a
      omega
  refine le_trans (f_le hcover) ?_
  omega

/-! ## The Book Inequality -/

theorem book_inequality_thm {G : SimpleGraph V} (hne : G.edgeFinset.Nonempty) : f G ≤ 2 * beta G - 1 := by
  obtain ⟨M, hM, hmax⟩ := beta_spec G
  have hsub := hM.1.subset
  -- M is nonempty
  have hMne : M.Nonempty := by
    obtain ⟨e, he⟩ := hne
    have h1 : Even2Matching G {e} :=
      ⟨⟨Finset.subset_iff.mpr (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact he), fun v =>
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)⟩,
        {e}, ∅, by simp [IsMatchingEdges], isMatchingEdges_empty, by simp, by simp⟩
    have := le_beta h1
    rw [Finset.card_singleton, ← hmax] at this
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty.mp hcon, Finset.card_empty] at this
    omega
  have hsum := handshake hM.1
  by_cases h1 : 2 ≤ (degSet M 1).card
  · exact le_trans (case_one hM hmax h1) (by rw [hmax])
  have hV1 : (degSet M 1).card = 0 := by omega
  have hdeg1 : ∀ a : V, deg M a ≠ 1 := by
    intro a h
    have ha : a ∈ degSet M 1 := mem_degSet.mpr h
    have hne1 : (degSet M 1).Nonempty := ⟨a, ha⟩
    rw [Finset.card_eq_zero] at hV1
    rw [hV1] at ha
    exact Finset.notMem_empty a ha
  -- Case two: some edge of G has an endpoint of degree zero
  by_cases hzero : ∃ e ∈ G.edgeFinset, ∃ w ∈ e, deg M w = 0
  · obtain ⟨e, he, w, hw, hw0⟩ := hzero
    obtain ⟨z, hz, hzw⟩ := exists_mem_ne he hw
    have hz2 : deg M z = 2 := by
      have hle := hM.1.deg_le_two z
      by_contra hc
      have hz0 : deg M z = 0 := by
        have : deg M z ≠ 1 := hdeg1 z
        omega
      exact no_augment hM hmax he hw hz hzw.symm (by omega) (by omega)
        (not_reach_of_deg_zero hzw.symm hw0)
    obtain ⟨e₀, he₀, hze₀⟩ := exists_edge_of_deg_pos (show 0 < deg M z by omega)
    have heq : s(w, z) = e := eq_of_mem_mem hw hz hzw.symm
    have he₁ : s(w, z) ∈ G.edgeFinset := heq ▸ he
    have he₁M : s(w, z) ∉ M := fun hm => not_mem_of_deg_zero hw0 hm mem_l
    have hM' := even2_swap hM he₀ he₁ he₁M (by
      intro a ha
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact Or.inr hw0
      · exact Or.inl hze₀)
    have hnotMem : s(w, z) ∉ M.erase e₀ := fun h => he₁M ((Finset.mem_erase.mp h).2)
    have hpos : 0 < beta G := by
      rw [← hmax]
      exact Finset.Nonempty.card_pos hMne
    have hcard' : (insert s(w, z) (M.erase e₀)).card = beta G := by
      rw [Finset.card_insert_of_notMem hnotMem, Finset.card_erase_of_mem he₀, hmax]
      omega
    -- `w` and the other endpoint of `e₀` have degree one in the new matching
    have hwn : w ∉ e₀ := fun h => not_mem_of_deg_zero hw0 he₀ h
    have hw1 : deg (insert s(w, z) (M.erase e₀)) w = 1 := by
      rw [deg_insert hnotMem, ite_eq_left mem_l, deg_erase he₀, ite_eq_right hwn, hw0]
    obtain ⟨p, hp, hpz⟩ := exists_mem_ne (hsub he₀) hze₀
    have hp2 : deg M p = 2 := by
      have hle := hM.1.deg_le_two p
      have hpos : 0 < deg M p := deg_pos_of_mem he₀ hp
      have : deg M p ≠ 1 := hdeg1 p
      omega
    have hpn : p ∉ s(w, z) := by
      intro hc
      rcases Sym2.mem_iff.mp hc with rfl | rfl
      · omega
      · exact hpz rfl
    have hp1 : deg (insert s(w, z) (M.erase e₀)) p = 1 := by
      rw [deg_insert hnotMem, ite_eq_right hpn, deg_erase he₀]
      have heq0 : s(p, z) = e₀ := eq_of_mem_mem hp hze₀ hpz
      rw [ite_eq_left (by rw [← heq0]; exact mem_l), hp2]
    have htwo : 2 ≤ (degSet (insert s(w, z) (M.erase e₀)) 1).card := by
      have hsub2 : {w, p} ⊆ degSet (insert s(w, z) (M.erase e₀)) 1 := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact mem_degSet.mpr hw1
        · exact mem_degSet.mpr hp1
      have hwp : w ≠ p := by
        intro h
        rw [← h] at hp2
        omega
      have := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem (by simp [hwp]), Finset.card_singleton] at this
      exact this
    exact le_trans (case_one hM' hcard' htwo) (by rw [hcard'])
  -- Case three: every edge of G has both endpoints of degree two
  · obtain ⟨e₀, he₀⟩ := hMne
    induction e₀ using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := ne_of_mem_edge hsub he₀
      have ha2 : deg M a = 2 := by
        have hpos : 0 < deg M a := deg_pos_of_mem he₀ mem_l
        have hle := hM.1.deg_le_two a
        have : deg M a ≠ 1 := hdeg1 a
        omega
      have hb2 : deg M b = 2 := by
        have hpos : 0 < deg M b := deg_pos_of_mem he₀ mem_r
        have hle := hM.1.deg_le_two b
        have : deg M b ≠ 1 := hdeg1 b
        omega
      have hall : ∀ e ∈ G.edgeFinset, ∀ c ∈ e, deg M c = 2 := by
        intro e he c hc
        have hc0 : deg M c ≠ 0 := fun h0 => hzero ⟨e, he, c, hc, h0⟩
        have : deg M c ≠ 1 := hdeg1 c
        have hle := hM.1.deg_le_two c
        have hpos : 0 < deg M c := by omega
        omega
      have hcover : Is2Cover G (((degSet M 2).erase a).erase b) {s(a, b)} := by
        refine ⟨Finset.subset_iff.mpr (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hsub he₀), ?_⟩
        intro e he
        by_cases heq : e = s(a, b)
        · exact Or.inr (by rw [heq]; simp)
        · refine Or.inl ?_
          induction e using Sym2.inductionOn with
          | _ c d =>
            have hcd : c ≠ d := G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp
              ((SimpleGraph.mem_edgeFinset (G := G)).mp he))
            have hmem : ∀ t ∈ s(c, d), t ≠ a → t ≠ b →
                t ∈ ((degSet M 2).erase a).erase b := by
              intro t ht hta htb
              exact Finset.mem_erase.mpr ⟨htb,
                Finset.mem_erase.mpr ⟨hta, mem_degSet.mpr (hall s(c, d) he t ht)⟩⟩
            by_cases hca : c = a
            · exact ⟨d, mem_r, hmem d mem_r (fun h => hcd (hca.trans h.symm))
                (fun h => heq (by rw [hca, h]))⟩
            · by_cases hcb : c = b
              · exact ⟨d, mem_r, hmem d mem_r (fun h => heq (by rw [hcb, h, Sym2.eq_swap]))
                  (fun h => hcd (hcb.trans h.symm))⟩
              · exact ⟨c, mem_l, hmem c mem_l hca hcb⟩
      refine le_trans (f_le hcover) ?_
      have hcard : (((degSet M 2).erase a).erase b).card = (degSet M 2).card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, mem_degSet.mpr hb2⟩),
          Finset.card_erase_of_mem (mem_degSet.mpr ha2), Nat.sub_sub]
      rw [hcard, Finset.card_singleton, ← hmax]
      have hV2ge : 2 ≤ (degSet M 2).card := by
        have hsub2 : {a, b} ⊆ degSet M 2 := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact mem_degSet.mpr ha2
          · exact mem_degSet.mpr hb2
        have hcard2 := Finset.card_le_card hsub2
        rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton] at hcard2
        exact hcard2
      rw [hV1] at hsum
      omega

end Book167

end
