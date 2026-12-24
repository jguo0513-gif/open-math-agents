import OMAReductions.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1

/-!
# Step H1: Strictly Balanced Rooted Graphs H1 and H0 with Tree-Pattern Isolation

Constructs the strictly balanced 1-rooted graph H1 and 2-rooted graph H0 via the
Sturmian cycle-plus-chords method and proves the H1/H0 isolation lemmas for planted
tree patterns with arbitrary extra edges disjoint from the planted block.
-/

open FirstOrder Filter MeasureTheory Topology ShelahSpencerZeroOneLaw

namespace ShelahSpencerStepH1

private structure RootedGraph (r v : ℕ) where
  graph : SimpleGraph (Fin r ⊕ Fin v)
  decAdj : DecidableRel graph.Adj
  no_root_edge : ∀ i j : Fin r, ¬graph.Adj (.inl i) (.inl j)

private instance {r v : ℕ} (H : RootedGraph r v) : DecidableRel H.graph.Adj := H.decAdj

private def RootedGraph.edgeCount {r v : ℕ} (H : RootedGraph r v) : ℕ :=
  H.graph.edgeFinset.card

private def RootedGraph.interiorGraph {r v : ℕ} (H : RootedGraph r v) : SimpleGraph (Fin v) where
  Adj u w := H.graph.Adj (.inr u) (.inr w)
  symm := ⟨fun _ _ h => H.graph.symm.symm _ _ h⟩
  loopless := ⟨fun u h => H.graph.loopless.irrefl (.inr u) h⟩

private instance {r v : ℕ} (H : RootedGraph r v) : DecidableRel H.interiorGraph.Adj :=
  fun u w => H.decAdj (.inr u) (.inr w)

private def RootedGraph.rootDeg {r v : ℕ} (H : RootedGraph r v) (u : Fin v) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => H.graph.Adj (.inl i) (.inr u))).card

private noncomputable def RootedGraph.subEdgeCount {r v : ℕ} (H : RootedGraph r v) (T : Finset (Fin v)) : ℕ :=
  letI := Classical.decPred (fun e : Sym2 (Fin r ⊕ Fin v) =>
    ∀ x ∈ e, match x with
      | .inl _ => True
      | .inr u => u ∈ T)
  (H.graph.edgeFinset.filter fun e =>
    ∀ x ∈ e, match x with
      | .inl _ => True
      | .inr u => u ∈ T).card

private lemma RootedGraph.subEdgeCount_univ {r v : ℕ} (H : RootedGraph r v) :
    H.subEdgeCount Finset.univ = H.edgeCount := by
  classical
  unfold subEdgeCount edgeCount
  congr 1
  ext e
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro _ x _
  cases x <;> simp

/-- Double-counting formula for subEdgeCount using an edge weight function w on interior edges
satisfying w u v + w v u = 1 for adjacent u, v and 0 otherwise. -/
private lemma RootedGraph.sum_weight_eq_subEdgeCount {r v : ℕ} (H : RootedGraph r v)
    (w : Fin v → Fin v → ℝ)
    (hw_zero : ∀ u x : Fin v, ¬H.interiorGraph.Adj u x → w u x = 0)
    (hw_symm : ∀ u x : Fin v, H.interiorGraph.Adj u x → w u x + w x u = 1)
    (T : Finset (Fin v)) :
    (∑ u ∈ T, ((H.rootDeg u : ℝ) + ∑ x : Fin v, w u x)) =
      (H.subEdgeCount T : ℝ) + ∑ u ∈ T, ∑ x ∈ Tᶜ, w u x := by
  have hsplit_inner : ∀ u ∈ T,
      ∑ x : Fin v, w u x = (∑ x ∈ T, w u x) + ∑ x ∈ Tᶜ, w u x := by
    intro u _
    exact (Finset.sum_add_sum_compl T (fun x => w u x)).symm
  have hlhs :
      (∑ u ∈ T, ((H.rootDeg u : ℝ) + ∑ x : Fin v, w u x)) =
        (∑ u ∈ T, (H.rootDeg u : ℝ)) + (∑ u ∈ T, ∑ x ∈ T, w u x) +
          (∑ u ∈ T, ∑ x ∈ Tᶜ, w u x) := by
    calc
      ∑ u ∈ T, ((H.rootDeg u : ℝ) + ∑ x : Fin v, w u x)
          = (∑ u ∈ T, (H.rootDeg u : ℝ)) + ∑ u ∈ T, ∑ x : Fin v, w u x :=
            Finset.sum_add_distrib
      _ = (∑ u ∈ T, (H.rootDeg u : ℝ)) +
            ∑ u ∈ T, ((∑ x ∈ T, w u x) + ∑ x ∈ Tᶜ, w u x) := by
            congr 1
            exact Finset.sum_congr rfl hsplit_inner
      _ = (∑ u ∈ T, (H.rootDeg u : ℝ)) + (∑ u ∈ T, ∑ x ∈ T, w u x) +
            (∑ u ∈ T, ∑ x ∈ Tᶜ, w u x) := by
            rw [Finset.sum_add_distrib, add_assoc]
  rw [hlhs]
  congr 1
  -- Partition subEdgeCount T into root-to-T edges and interior-T edges
  let E_root : Finset (Sym2 (Fin r ⊕ Fin v)) :=
    H.graph.edgeFinset.filter fun e =>
      (∃ i : Fin r, ∃ u ∈ T, e = s(.inl i, .inr u))
  let E_int : Finset (Sym2 (Fin r ⊕ Fin v)) :=
    H.graph.edgeFinset.filter fun e =>
      (∃ u ∈ T, ∃ x ∈ T, e = s(.inr u, .inr x))
  have hdisj : Disjoint E_root E_int := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [E_root, E_int, Finset.mem_filter] at h1 h2
    rcases h1.2 with ⟨i, u, _, rfl⟩
    rcases h2.2 with ⟨a, _, b, _, heq⟩
    have hmem : Sum.inl i ∈ s(Sum.inr a, Sum.inr b) := by
      rw [← heq]; simp
    simp at hmem
  have hunion :
      (letI := Classical.decPred (fun e : Sym2 (Fin r ⊕ Fin v) =>
        ∀ x ∈ e, match x with | .inl _ => True | .inr u => u ∈ T)
      H.graph.edgeFinset.filter (fun e =>
        ∀ x ∈ e, match x with | .inl _ => True | .inr u => u ∈ T)) = E_root ∪ E_int := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, E_root, E_int]
    constructor
    · rintro ⟨he, hall⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : H.graph.Adj x y := H.graph.mem_edgeFinset.mp he
        cases x with
        | inl i =>
          cases y with
          | inl j => exact (H.no_root_edge i j hadj).elim
          | inr u =>
            left
            refine ⟨he, i, u, ?_, rfl⟩
            have := hall (.inr u) (by simp)
            simpa using this
        | inr u =>
          cases y with
          | inl i =>
            left
            refine ⟨he, i, u, ?_, Sym2.eq_swap⟩
            have := hall (.inr u) (by simp)
            simpa using this
          | inr x' =>
            right
            refine ⟨he, u, ?_, x', ?_, rfl⟩
            · simpa using hall (.inr u) (by simp)
            · simpa using hall (.inr x') (by simp)
    · rintro (⟨he, i, u, hu, rfl⟩ | ⟨he, u, hu, x', hx', rfl⟩)
      · refine ⟨he, ?_⟩
        intro z hz
        simp only [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> simp [hu]
      · refine ⟨he, ?_⟩
        intro z hz
        simp only [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> simp [hu, hx']
  have hsub_eq : (H.subEdgeCount T : ℝ) = (E_root.card : ℝ) + (E_int.card : ℝ) := by
    classical
    unfold subEdgeCount
    rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  rw [hsub_eq]
  congr 1
  · -- Root edges count equals sum of rootDeg
    have hbij : E_root.card = ∑ u ∈ T, H.rootDeg u := by
      have : E_root = T.biUnion fun u =>
          (Finset.univ.filter fun i : Fin r => H.graph.Adj (.inl i) (.inr u)).image
            fun i => s(.inl i, .inr u) := by
        ext e
        simp only [E_root, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨he, i, u, hu, rfl⟩
          exact ⟨u, hu, i, H.graph.mem_edgeFinset.mp he, rfl⟩
        · rintro ⟨u, hu, i, hadj, rfl⟩
          exact ⟨H.graph.mem_edgeFinset.mpr hadj, i, u, hu, rfl⟩
      rw [this, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        unfold rootDeg
        rw [Finset.card_image_of_injective]
        intro i j hij
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hij
        rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Sum.inl.inj h1
        · cases h1
      · intro u hu u' hu' hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
        rcases he1 with ⟨i, _, rfl⟩
        rcases he2 with ⟨j, _, heq⟩
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne (Sum.inr.inj h2).symm
        · cases h1
    exact_mod_cast hbij.symm
  · -- Interior edges count equals sum of w u x over u, x in T
    have hdouble :
        2 * (∑ u ∈ T, ∑ x ∈ T, w u x) = 2 * (E_int.card : ℝ) := by
      have hsym_sum : ∑ u ∈ T, ∑ x ∈ T, w u x = ∑ u ∈ T, ∑ x ∈ T, w x u := Finset.sum_comm
      calc
        2 * (∑ u ∈ T, ∑ x ∈ T, w u x)
            = (∑ u ∈ T, ∑ x ∈ T, w u x) + (∑ u ∈ T, ∑ x ∈ T, w x u) := by
              rw [← hsym_sum, two_mul]
        _ = ∑ u ∈ T, ∑ x ∈ T, (w u x + w x u) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_distrib).symm
        _ = ∑ u ∈ T, ∑ x ∈ T, (if H.interiorGraph.Adj u x then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
              by_cases hadj : H.interiorGraph.Adj u x
              · simp [hadj, hw_symm u x hadj]
              · simp [hadj, hw_zero u x hadj, hw_zero x u (fun h => hadj (H.interiorGraph.symm.symm _ _ h))]
        _ = ∑ p ∈ (T ×ˢ T).filter (fun p => H.interiorGraph.Adj p.1 p.2), (1 : ℝ) := by
              rw [← Finset.sum_product', Finset.sum_filter]
        _ = (((T ×ˢ T).filter (fun p => H.interiorGraph.Adj p.1 p.2)).card : ℝ) := by
              simp
        _ = 2 * (E_int.card : ℝ) := by
              -- Each edge e in E_int has exactly 2 ordered pairs (u, x) in T x T
              have hcard :
                  ((T ×ˢ T).filter (fun p => H.interiorGraph.Adj p.1 p.2)).card =
                    2 * E_int.card := by
                have hfib := Finset.card_eq_sum_card_fiberwise
                  (s := (T ×ˢ T).filter (fun p => H.interiorGraph.Adj p.1 p.2))
                  (t := E_int)
                  (f := fun p => s(.inr p.1, .inr p.2))
                  (by
                    intro p hp
                    have hp' := Finset.mem_filter.mp hp
                    have hmem := Finset.mem_product.mp hp'.1
                    rw [Finset.mem_coe, Finset.mem_filter]
                    exact ⟨H.graph.mem_edgeFinset.mpr hp'.2, p.1, hmem.1, p.2, hmem.2, rfl⟩)
                rw [hfib]
                calc
                  ∑ e ∈ E_int,
                      (((T ×ˢ T).filter (fun p => H.interiorGraph.Adj p.1 p.2)).filter
                        fun p => s(.inr p.1, .inr p.2) = e).card
                      = ∑ _e ∈ E_int, 2 := by
                        refine Finset.sum_congr rfl fun e he => ?_
                        simp only [E_int, Finset.mem_filter] at he
                        rcases he with ⟨he_mem, u, hu, x, hx, rfl⟩
                        have hadj : H.interiorGraph.Adj u x := H.graph.mem_edgeFinset.mp he_mem
                        have hne : u ≠ x := H.interiorGraph.ne_of_adj hadj
                        have hset :
                            (((T ×ˢ T).filter (fun p => H.interiorGraph.Adj p.1 p.2)).filter
                              fun p => s((.inr p.1 : Fin r ⊕ Fin v), (.inr p.2 : Fin r ⊕ Fin v)) = s(.inr u, .inr x)) =
                            {(u, x), (x, u)} := by
                          ext ⟨a, c⟩
                          change (a, c) ∈ _ ↔ (a, c) ∈ _
                          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff',
                            Prod.swap_prod_mk, Sum.inr.injEq]
                          constructor
                          · rintro ⟨_, hpair⟩
                            exact hpair
                          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                            · exact ⟨⟨⟨hu, hx⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
                            · exact ⟨⟨⟨hx, hu⟩, H.interiorGraph.symm.symm _ _ hadj⟩, Or.inr ⟨rfl, rfl⟩⟩
                        rw [hset, Finset.card_pair]
                        intro h
                        exact hne (Prod.mk.inj h).1
                  _ = 2 * E_int.card := by simp [mul_comm]
              exact_mod_cast hcard
    linarith

/-- Fractional weight characterization of strict balance:
If the interior graph is connected and every interior vertex has total weight b/a,
then v = (a/b) * edgeCount and every proper nonempty T has T.card - (a/b) * subEdgeCount T >= 1/b. -/
private lemma RootedGraph.strictly_balanced_of_weights {r v a b : ℕ}
    (H : RootedGraph r v)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hconn : H.interiorGraph.Connected)
    (w : Fin v → Fin v → ℝ)
    (hw_zero : ∀ u x : Fin v, ¬H.interiorGraph.Adj u x → w u x = 0)
    (hw_pos : ∀ u x : Fin v, H.interiorGraph.Adj u x → 0 < w u x)
    (hw_symm : ∀ u x : Fin v, H.interiorGraph.Adj u x → w u x + w x u = 1)
    (hsum : ∀ u : Fin v, (H.rootDeg u : ℝ) + ∑ x : Fin v, w u x = (b : ℝ) / (a : ℝ)) :
    b * v = a * H.edgeCount ∧
      ∀ T : Finset (Fin v), T.Nonempty → T ≠ Finset.univ →
        (T.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (H.subEdgeCount T : ℝ) ≥ 1 / (b : ℝ) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · have h := H.sum_weight_eq_subEdgeCount w hw_zero hw_symm Finset.univ
    simp only [Finset.compl_univ, Finset.sum_empty, Finset.sum_const_zero, add_zero, H.subEdgeCount_univ] at h
    have hlhs : ∑ u ∈ (Finset.univ : Finset (Fin v)),
        ((H.rootDeg u : ℝ) + ∑ x : Fin v, w u x) = (v : ℝ) * ((b : ℝ) / (a : ℝ)) := by
      simp [hsum]
    rw [hlhs] at h
    have hreal : (b : ℝ) * (v : ℝ) = (a : ℝ) * (H.edgeCount : ℝ) := by
      have h1 : (v : ℝ) * ((b : ℝ) / (a : ℝ)) * (a : ℝ) = (H.edgeCount : ℝ) * (a : ℝ) :=
        congrArg (· * (a : ℝ)) h
      field_simp [ha_pos.ne'] at h1
      linarith
    exact_mod_cast hreal
  · intro T hne hnu
    have hcompl_ne : Tᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hnu (by simpa [Finset.compl_eq_empty_iff] using hempty)
    rcases hne with ⟨u₀, hu₀⟩
    rcases hcompl_ne with ⟨x₀, hx₀⟩
    -- Find a crossing edge from T to Tᶜ using connectedness
    have hcross : ∃ u ∈ T, ∃ x ∈ Tᶜ, H.interiorGraph.Adj u x := by
      obtain ⟨p⟩ := hconn u₀ x₀
      have hwalk : ∀ {s t : Fin v} (q : H.interiorGraph.Walk s t),
          s ∈ T → t ∈ Tᶜ → ∃ u ∈ T, ∃ x ∈ Tᶜ, H.interiorGraph.Adj u x := by
        intro s t q hs ht
        induction q with
        | nil =>
          exact (Finset.mem_compl.mp ht hs).elim
        | @cons s₁ s₂ t₁ hadj q' ih =>
          by_cases hs₂ : s₂ ∈ T
          · exact ih hs₂ ht
          · exact ⟨s₁, hs, s₂, Finset.mem_compl.mpr hs₂, hadj⟩
      exact hwalk p hu₀ hx₀
    rcases hcross with ⟨u₁, hu₁, x₁, hx₁, hadj₁⟩
    have hcross_pos : 0 < ∑ u ∈ T, ∑ x ∈ Tᶜ, w u x := by
      have hw_nonneg : ∀ u x : Fin v, 0 ≤ w u x := by
        intro u x
        by_cases h : H.interiorGraph.Adj u x
        · exact (hw_pos u x h).le
        · rw [hw_zero u x h]
      calc
        0 < w u₁ x₁ := hw_pos u₁ x₁ hadj₁
        _ ≤ ∑ x ∈ Tᶜ, w u₁ x :=
            Finset.single_le_sum (fun x _ => hw_nonneg u₁ x) hx₁
        _ ≤ ∑ u ∈ T, ∑ x ∈ Tᶜ, w u x :=
            Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun x _ => hw_nonneg u x) hu₁
    have h := H.sum_weight_eq_subEdgeCount w hw_zero hw_symm T
    have hlhs : ∑ u ∈ T, ((H.rootDeg u : ℝ) + ∑ x : Fin v, w u x) =
        (T.card : ℝ) * ((b : ℝ) / (a : ℝ)) := by
      simp [hsum]
    rw [hlhs] at h
    have hlt_real : (H.subEdgeCount T : ℝ) < (T.card : ℝ) * ((b : ℝ) / (a : ℝ)) := by linarith
    have hlt_mul : (a : ℝ) * (H.subEdgeCount T : ℝ) < (b : ℝ) * (T.card : ℝ) := by
      have := mul_lt_mul_of_pos_left hlt_real ha_pos
      field_simp [ha_pos.ne'] at this
      linarith
    have hlt_nat : a * H.subEdgeCount T < b * T.card := by exact_mod_cast hlt_mul
    have hle_nat : a * H.subEdgeCount T + 1 ≤ b * T.card := hlt_nat
    have hle_real : (a : ℝ) * (H.subEdgeCount T : ℝ) + 1 ≤ (b : ℝ) * (T.card : ℝ) := by
      exact_mod_cast hle_nat
    rw [ge_iff_le]
    have hbne : (b : ℝ) ≠ 0 := hb_pos.ne'
    have := div_le_div_of_nonneg_right hle_real hb_pos.le
    field_simp [hbne] at this ⊢
    linarith

/-- Cyclic distance between two indices in Fin v. -/
private def cyclicDist (v : ℕ) (x y : Fin v) : ℕ :=
  min ((x.val + v - y.val) % v) ((y.val + v - x.val) % v)

private lemma cyclicDist_self (v : ℕ) (x : Fin v) : cyclicDist v x x = 0 := by
  unfold cyclicDist
  have h : (x.val + v - x.val) % v = 0 := by
    rw [Nat.add_sub_cancel_left, Nat.mod_self]
  simp [h]

private lemma cyclicDist_symm (v : ℕ) (x y : Fin v) : cyclicDist v x y = cyclicDist v y x := by
  unfold cyclicDist
  exact min_comm _ _

private lemma cyclicDist_triangle (v : ℕ) (x y z : Fin v) :
    cyclicDist v x z ≤ cyclicDist v x y + cyclicDist v y z := by
  have hv : 0 < v := x.pos
  have hdir : ∀ a b c : Fin v,
      (a.val + v - c.val) % v ≤ (a.val + v - b.val) % v + (b.val + v - c.val) % v := by
    intro a b c
    have hmod : (a.val + v - c.val) % v =
        (((a.val + v - b.val) % v) + ((b.val + v - c.val) % v)) % v := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have hab : a.val + v - b.val + (b.val + v - c.val) = (a.val + v - c.val) + v := by omega
      rw [hab, Nat.add_mod_right]
    rw [hmod]
    exact Nat.mod_le _ _
  unfold cyclicDist
  have h1 : (x.val + v - z.val) % v ≤ (x.val + v - y.val) % v + (y.val + v - z.val) % v :=
    hdir x y z
  have h2 : (z.val + v - x.val) % v ≤ (z.val + v - y.val) % v + (y.val + v - x.val) % v :=
    hdir z y x
  have h3 : (x.val + v - z.val) % v ≤ (y.val + v - x.val) % v + (y.val + v - z.val) % v ∨
      (z.val + v - x.val) % v ≤ (y.val + v - x.val) % v + (y.val + v - z.val) % v := by
    have ha := x.isLt; have hb := y.isLt; have hc := z.isLt
    have hmod_sub : ∀ (p q : ℕ), p < v → q < v →
        (p + v - q) % v = if q ≤ p then p - q else p + v - q := by
      intro p q hp hq
      by_cases hle : q ≤ p
      · simp only [hle, ite_true]
        have hx : p + v - q = (p - q) + v := by omega
        rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [hle, ite_false]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hmod_sub x.val z.val ha hc, hmod_sub z.val x.val hc ha,
        hmod_sub y.val x.val hb ha, hmod_sub y.val z.val hb hc]
    split_ifs <;> omega
  have h4 : (x.val + v - z.val) % v ≤ (x.val + v - y.val) % v + (z.val + v - y.val) % v ∨
      (z.val + v - x.val) % v ≤ (x.val + v - y.val) % v + (z.val + v - y.val) % v := by
    have ha := x.isLt; have hb := y.isLt; have hc := z.isLt
    have hmod_sub : ∀ (p q : ℕ), p < v → q < v →
        (p + v - q) % v = if q ≤ p then p - q else p + v - q := by
      intro p q hp hq
      by_cases hle : q ≤ p
      · simp only [hle, ite_true]
        have hx : p + v - q = (p - q) + v := by omega
        rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [hle, ite_false]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hmod_sub x.val z.val ha hc, hmod_sub z.val x.val hc ha,
        hmod_sub x.val y.val ha hb, hmod_sub z.val y.val hc hb]
    split_ifs <;> omega
  omega

private lemma cyclicDist_eq_of_add_mod {v d : ℕ} (hd : d ≤ v / 2) (x y : Fin v)
    (h : y.val = (x.val + d) % v) : cyclicDist v x y = d := by
  have hx := x.isLt
  have hy := y.isLt
  have hv : 0 < v := x.pos
  unfold cyclicDist
  have hdiff_v : ∀ p q : ℕ, p < v → q < v →
      (p + v - q) % v = if q ≤ p then p - q else p + v - q := by
    intro p q hp hq
    by_cases hle : q ≤ p
    · rw [if_pos hle]
      have hx : p + v - q = (p - q) + v := by omega
      rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hle]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : (y.val + v - x.val) % v = d := by
    rw [hdiff_v y.val x.val hy hx]
    by_cases hlt : x.val + d < v
    · have : y.val = x.val + d := by rw [h, Nat.mod_eq_of_lt hlt]
      split_ifs <;> omega
    · have : y.val = x.val + d - v := by
        rw [h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> omega
  have h2 : d ≤ (x.val + v - y.val) % v := by
    rw [hdiff_v x.val y.val hx hy]
    by_cases hlt : x.val + d < v
    · have : y.val = x.val + d := by rw [h, Nat.mod_eq_of_lt hlt]
      split_ifs <;> omega
    · have : y.val = x.val + d - v := by
        rw [h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> omega
  rw [h1]
  exact min_eq_right h2

/-- Short-chord metric bound: if every edge changes cyclic coordinate by at most D,
then any walk of length L satisfies cyclicDist x y ≤ L * D. -/
private lemma cyclicDist_le_walk_length_mul {v D : ℕ} {G : SimpleGraph (Fin v)}
    (hshort : ∀ x y : Fin v, G.Adj x y → cyclicDist v x y ≤ D)
    {x y : Fin v} (p : G.Walk x y) : cyclicDist v x y ≤ p.length * D := by
  induction p with
  | nil => simp [cyclicDist_self]
  | @cons a b c hadj q ih =>
    calc
      cyclicDist v a c ≤ cyclicDist v a b + cyclicDist v b c := cyclicDist_triangle v a b c
      _ ≤ D + q.length * D := add_le_add (hshort a b hadj) ih
      _ = (q.length + 1) * D := by ring

/-- Cyclic shift adjacency on Fin v with offset d (for 1 ≤ d and 2*d < v). -/
private def circAdj (v d : ℕ) (x y : Fin v) : Prop :=
  y.val = (x.val + d) % v ∨ x.val = (y.val + d) % v

private instance (v d : ℕ) : DecidableRel (circAdj v d) :=
  fun x y => inferInstanceAs (Decidable (_ ∨ _))

private lemma circAdj_symm (v d : ℕ) (x y : Fin v) (h : circAdj v d x y) : circAdj v d y x :=
  h.symm

private lemma circAdj_irrefl {v d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < v) (x : Fin v) :
    ¬circAdj v d x x := by
  have hx := x.isLt
  intro h
  rcases h with h | h <;> {
    by_cases hlt : x.val + d < v
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have : (x.val + d) % v = x.val + d - v := by
        have heq : x.val + d = (x.val + d - v) + v := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at h; omega
  }

private lemma circAdj_cyclicDist {v d : ℕ} (hd : d ≤ v / 2) (x y : Fin v)
    (h : circAdj v d x y) : cyclicDist v x y = d := by
  rcases h with h | h
  · exact cyclicDist_eq_of_add_mod hd x y h
  · rw [cyclicDist_symm]; exact cyclicDist_eq_of_add_mod hd y x h

private lemma circAdj_card_neighbors {v d : ℕ} (hd1 : 1 ≤ d) (hd2 : 2 * d < v) (x : Fin v) :
    (Finset.univ.filter (fun y : Fin v => circAdj v d x y)).card = 2 := by
  have hx := x.isLt
  let y1 : Fin v := ⟨(x.val + d) % v, Nat.mod_lt _ x.pos⟩
  let y2 : Fin v := ⟨(x.val + v - d) % v, Nat.mod_lt _ x.pos⟩
  have hne : y1 ≠ y2 := by
    intro h
    have hv : (x.val + d) % v = (x.val + v - d) % v := congrArg Fin.val h
    have hdiff1 : (x.val + d) % v = if x.val + d < v then x.val + d else x.val + d - v := by
      by_cases hlt : x.val + d < v
      · simp [hlt, Nat.mod_eq_of_lt hlt]
      · rw [if_neg hlt, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hdiff2 : (x.val + v - d) % v = if x.val < d then x.val + v - d else x.val - d := by
      by_cases hlt : x.val < d
      · rw [if_pos hlt]; exact Nat.mod_eq_of_lt (by omega)
      · rw [if_neg hlt]
        have heq : x.val + v - d = (x.val - d) + v := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hdiff1, hdiff2] at hv
    split_ifs at hv <;> omega
  have hset : Finset.univ.filter (fun y : Fin v => circAdj v d x y) = {y1, y2} := by
    ext y
    have hy := y.isLt
    change y ∈ Finset.univ.filter (fun y : Fin v => circAdj v d x y) ↔ y ∈ ({y1, y2} : Finset (Fin v))
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, circAdj, Fin.ext_iff, y1, y2]
    constructor
    · rintro (h | h)
      · left; exact h
      · right
        have : (y.val + d) % v = x.val := h.symm
        by_cases hlt : y.val + d < v
        · rw [Nat.mod_eq_of_lt hlt] at this
          have heq : x.val + v - d = y.val + v := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
        · have heq : y.val + d = (y.val + d - v) + v := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this
          have heq2 : x.val + v - d = y.val := by omega
          rw [heq2, Nat.mod_eq_of_lt hy]
    · rintro (h | h)
      · left; exact h
      · right
        have heq : (y.val + d) % v = ((x.val + v - d) % v + d) % v := by rw [h]
        rw [heq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq2 : x.val + v - d + d = x.val + v := by omega
        rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  rw [hset, Finset.card_pair hne]

/-- Subset-layer adjacency: given a sorted list/embedding of m elements of Fin v
(via an injective order-preserving map idx : Fin m → Fin v) and a step s with 2*s < m,
connect idx(t) to idx((t + s) % m). -/
private def subsetLayerAdj {v m : ℕ} (idx : Fin m → Fin v) (s : ℕ) (x y : Fin v) : Prop :=
  ∃ t : Fin m,
    (x = idx t ∧ y = idx ⟨(t.val + s) % m, Nat.mod_lt _ t.pos⟩) ∨
    (y = idx t ∧ x = idx ⟨(t.val + s) % m, Nat.mod_lt _ t.pos⟩)

private instance {v m : ℕ} (idx : Fin m → Fin v) (s : ℕ) : DecidableRel (subsetLayerAdj idx s) :=
  fun x y => inferInstanceAs (Decidable (∃ _ : Fin m, _))

private lemma subsetLayerAdj_symm {v m : ℕ} (idx : Fin m → Fin v) (s : ℕ) (x y : Fin v)
    (h : subsetLayerAdj idx s x y) : subsetLayerAdj idx s y x := by
  rcases h with ⟨t, h1 | h2⟩
  · exact ⟨t, Or.inr h1⟩
  · exact ⟨t, Or.inl h2⟩

private lemma subsetLayerAdj_irrefl {v m : ℕ} (idx : Fin m → Fin v) (hidx : Function.Injective idx)
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < m) (x : Fin v) : ¬subsetLayerAdj idx s x x := by
  rintro ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> {
    have heq : t = ⟨(t.val + s) % m, Nat.mod_lt _ t.pos⟩ := hidx (h1.symm.trans h2)
    have hv : t.val = (t.val + s) % m := congrArg Fin.val heq
    have ht := t.isLt
    by_cases hlt : t.val + s < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hred : (t.val + s) % m = t.val + s - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hred] at hv; omega
  }

private lemma subsetLayerAdj_card_neighbors_of_mem {v m : ℕ} (idx : Fin m → Fin v)
    (hidx : Function.Injective idx) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : 2 * s < m) (t : Fin m) :
    (Finset.univ.filter (fun y : Fin v => subsetLayerAdj idx s (idx t) y)).card = 2 := by
  have hm : 0 < m := t.pos
  have ht := t.isLt
  let t1 : Fin m := ⟨(t.val + s) % m, Nat.mod_lt _ hm⟩
  let t2 : Fin m := ⟨(t.val + m - s) % m, Nat.mod_lt _ hm⟩
  have ht_ne : t1 ≠ t2 := by
    intro h
    have hv : (t.val + s) % m = (t.val + m - s) % m := congrArg Fin.val h
    have hdiff1 : (t.val + s) % m = if t.val + s < m then t.val + s else t.val + s - m := by
      by_cases hlt : t.val + s < m
      · simp [hlt, Nat.mod_eq_of_lt hlt]
      · rw [if_neg hlt, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hdiff2 : (t.val + m - s) % m = if t.val < s then t.val + m - s else t.val - s := by
      by_cases hlt : t.val < s
      · rw [if_pos hlt]; exact Nat.mod_eq_of_lt (by omega)
      · rw [if_neg hlt]
        have hx : t.val + m - s = (t.val - s) + m := by omega
        rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hdiff1, hdiff2] at hv
    split_ifs at hv <;> omega
  have hne : idx t1 ≠ idx t2 := fun h => ht_ne (hidx h)
  have hset : Finset.univ.filter (fun y : Fin v => subsetLayerAdj idx s (idx t) y) =
      {idx t1, idx t2} := by
    ext y
    change y ∈ Finset.univ.filter (fun y : Fin v => subsetLayerAdj idx s (idx t) y) ↔
      y ∈ ({idx t1, idx t2} : Finset (Fin v))
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, subsetLayerAdj]
    constructor
    · rintro ⟨t', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · left
        have : t' = t := hidx h1.symm
        subst this; exact h2
      · right
        have hstep : (t'.val + s) % m = t.val := (congrArg Fin.val (hidx h2.symm))
        have ht'eq : t' = t2 := by
          apply Fin.ext
          change t'.val = (t.val + m - s) % m
          have hlt' := t'.isLt
          by_cases hlt : t'.val + s < m
          · rw [Nat.mod_eq_of_lt hlt] at hstep
            have hx : t.val + m - s = t'.val + m := by omega
            rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
          · have hx : t'.val + s = (t'.val + s - m) + m := by omega
            rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hstep
            have hx2 : t.val + m - s = t'.val := by omega
            rw [hx2, Nat.mod_eq_of_lt hlt']
        rw [h1, ht'eq]
    · rintro (rfl | rfl)
      · exact ⟨t, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨t2, Or.inr ⟨rfl, ?_⟩⟩
        congr 1
        apply Fin.ext
        change t.val = ((t.val + m - s) % m + s) % m
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hx : t.val + m - s + s = t.val + m := by omega
        rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  rw [hset, Finset.card_pair hne]

private lemma subsetLayerAdj_card_neighbors_of_not_mem {v m : ℕ} (idx : Fin m → Fin v)
    (s : ℕ) (x : Fin v) (hx : ∀ t : Fin m, x ≠ idx t) :
    (Finset.univ.filter (fun y : Fin v => subsetLayerAdj idx s x y)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _
  rintro ⟨t, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · exact hx t h1
  · exact hx ⟨(t.val + s) % m, Nat.mod_lt _ t.pos⟩ h2

/-- Convert a finite subset S of Fin v into a strictly increasing map idx : Fin S.card → Fin v
together with cyclic gap bounds. -/
private def sortedEmb {v : ℕ} (S : Finset (Fin v)) : Fin S.card ↪o Fin v :=
  S.orderEmbOfFin rfl

private lemma sortedEmb_range {v : ℕ} (S : Finset (Fin v)) (x : Fin v) :
    (∃ t : Fin S.card, sortedEmb S t = x) ↔ x ∈ S := by
  constructor
  · rintro ⟨t, rfl⟩
    exact Finset.orderEmbOfFin_mem S rfl t
  · intro hx
    have : x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    exact this

/-- If every interval of length g (cyclic) contains at least one element of S,
then advancing 1 step in sortedEmb S increases cyclic coordinate by at most g (and at least 1),
provided S.card ≥ 2. -/
private lemma sortedEmb_step_bound {v g : ℕ} (S : Finset (Fin v)) (hcard : 2 ≤ S.card)
    (hdense : ∀ j : ℕ, j < v → ∃ d : ℕ, d < g ∧ (⟨(j + d) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => by subst h0; have hle := Finset.card_le_univ S; rw [Fintype.card_fin] at hle; omega))⟩ : Fin v) ∈ S)
    (t : Fin S.card) :
    let t' : Fin S.card := ⟨(t.val + 1) % S.card, Nat.mod_lt _ (by omega)⟩
    let step := ((sortedEmb S t').val + v - (sortedEmb S t).val) % v
    1 ≤ step ∧ step ≤ g := by
  have hv : 0 < v := (sortedEmb S t).pos
  have hS_pos : 0 < S.card := by omega
  intro t' step
  have hne : sortedEmb S t' ≠ sortedEmb S t := by
    intro h
    have heq := (sortedEmb S).injective h
    have hval : (t.val + 1) % S.card = t.val := congrArg Fin.val heq
    have ht := t.isLt
    by_cases hlt : t.val + 1 < S.card
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have : t.val + 1 = S.card := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hstep_pos : 1 ≤ step := by
    by_contra h0
    push_neg at h0
    have hzero : step = 0 := by omega
    apply hne; apply Fin.ext
    have h1 := (sortedEmb S t').isLt
    have h2 := (sortedEmb S t).isLt
    change ((sortedEmb S t').val + v - (sortedEmb S t).val) % v = 0 at hzero
    by_cases hle : (sortedEmb S t').val ≥ (sortedEmb S t).val
    · have hx : (sortedEmb S t').val + v - (sortedEmb S t).val =
          ((sortedEmb S t').val - (sortedEmb S t).val) + v := by omega
      rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hzero
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hzero
      omega
  refine ⟨hstep_pos, ?_⟩
  -- Find an element of S in [x + 1, x + g] mod v
  let j0 := ((sortedEmb S t).val + 1) % v
  rcases hdense j0 (Nat.mod_lt _ hv) with ⟨d, hd_lt, hmem⟩
  let z : Fin v := ⟨(j0 + d) % v, Nat.mod_lt _ hv⟩
  have hz_eq : z.val = ((sortedEmb S t).val + (d + 1)) % v := by
    change (((sortedEmb S t).val + 1) % v + d) % v = _
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  obtain ⟨u, hu⟩ := (sortedEmb_range S z).mpr hmem
  have hle_step : step ≤ d + 1 := by
    by_cases hlt : t.val + 1 < S.card
    · -- t' = t + 1, non-wrapping in Fin S.card
      have ht'_val : t'.val = t.val + 1 := Nat.mod_eq_of_lt hlt
      have hlt_emb : (sortedEmb S t).val < (sortedEmb S t').val :=
        (sortedEmb S).strictMono (show t < t' by change t.val < t'.val; rw [ht'_val]; omega)
      have hstep_eq : step = (sortedEmb S t').val - (sortedEmb S t).val := by
        change ((sortedEmb S t').val + v - (sortedEmb S t).val) % v = _
        have hx : (sortedEmb S t').val + v - (sortedEmb S t).val =
            ((sortedEmb S t').val - (sortedEmb S t).val) + v := by omega
        rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases hwrap : (sortedEmb S t).val + (d + 1) < v
      · have hz_v : z.val = (sortedEmb S t).val + (d + 1) := by
          rw [hz_eq, Nat.mod_eq_of_lt hwrap]
        have hu_gt : t < u := by
          by_contra hle
          push_neg at hle
          have := (sortedEmb S).monotone hle
          have : (sortedEmb S u).val ≤ (sortedEmb S t).val := this
          rw [hu, hz_v] at this; omega
        have htu : t' ≤ u := by
          change t'.val ≤ u.val
          have : t.val < u.val := hu_gt
          omega
        have := (sortedEmb S).monotone htu
        have hle_v : (sortedEmb S t').val ≤ z.val := by rw [← hu]; exact this
        omega
      · -- z wrapped around, so step < v - x ≤ d + 1
        have h1 := (sortedEmb S t').isLt
        omega
    · -- t = S.card - 1, t' = 0
      have ht_last : t.val = S.card - 1 := by have := t.isLt; omega
      have ht'_val : t'.val = 0 := by
        change (t.val + 1) % S.card = 0
        rw [ht_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have h0_le : (sortedEmb S t').val ≤ (sortedEmb S u).val :=
        (sortedEmb S).monotone (show t' ≤ u from by change t'.val ≤ u.val; omega)
      have hu_le : (sortedEmb S u).val ≤ (sortedEmb S t).val :=
        (sortedEmb S).monotone (show u ≤ t from by change u.val ≤ t.val; have := u.isLt; omega)
      have hwrap : (sortedEmb S t).val + (d + 1) ≥ v := by
        by_contra hnw
        push_neg at hnw
        have hz_v : z.val = (sortedEmb S t).val + (d + 1) := by
          rw [hz_eq, Nat.mod_eq_of_lt hnw]
        rw [hu, hz_v] at hu_le
        omega
      by_cases hbig : d + 1 < v
      · have hz_v : z.val = (sortedEmb S t).val + (d + 1) - v := by
          rw [hz_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hu, hz_v] at h0_le
        have hstep_eq : step = (sortedEmb S t').val + v - (sortedEmb S t).val := by
          change ((sortedEmb S t').val + v - (sortedEmb S t).val) % v = _
          have hlt_emb : (sortedEmb S t').val < (sortedEmb S t).val :=
            (sortedEmb S).strictMono (show t' < t by change t'.val < t.val; omega)
          exact Nat.mod_eq_of_lt (by omega)
        omega
      · have hlt_v : step < v := Nat.mod_lt _ hv
        omega
  omega

/-- Advancing s steps in sortedEmb S advances cyclic coordinate by in [s, s * g]. -/
private lemma sortedEmb_multi_step_bound {v g s : ℕ} (S : Finset (Fin v)) (hcard : 2 ≤ S.card)
    (hdense : ∀ j : ℕ, j < v → ∃ d : ℕ, d < g ∧ (⟨(j + d) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => by subst h0; have hle := Finset.card_le_univ S; rw [Fintype.card_fin] at hle; omega))⟩ : Fin v) ∈ S)
    (hsg : s * g ≤ v / 2)
    (t : Fin S.card) :
    let t' : Fin S.card := ⟨(t.val + s) % S.card, Nat.mod_lt _ (by omega)⟩
    s ≤ cyclicDist v (sortedEmb S t) (sortedEmb S t') ∧
      cyclicDist v (sortedEmb S t) (sortedEmb S t') ≤ s * g := by
  have hv : 0 < v := (sortedEmb S t).pos
  have hS_pos : 0 < S.card := by omega
  have hsum : ∀ n : ℕ, ∃ delta : ℕ, n ≤ delta ∧ delta ≤ n * g ∧
      (sortedEmb S ⟨(t.val + n) % S.card, Nat.mod_lt _ hS_pos⟩).val =
        ((sortedEmb S t).val + delta) % v := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, le_rfl, by simp, ?_⟩
      simp [Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt (sortedEmb S t).isLt]
    | succ n ih =>
      rcases ih with ⟨delta, hd_lo, hd_hi, hpos⟩
      let tn : Fin S.card := ⟨(t.val + n) % S.card, Nat.mod_lt _ hS_pos⟩
      let tn1 : Fin S.card := ⟨(tn.val + 1) % S.card, Nat.mod_lt _ hS_pos⟩
      have htn1_eq : tn1 = ⟨(t.val + (n + 1)) % S.card, Nat.mod_lt _ hS_pos⟩ := by
        apply Fin.ext
        change ((t.val + n) % S.card + 1) % S.card = (t.val + (n + 1)) % S.card
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hsb := sortedEmb_step_bound S hcard hdense tn
      let step := ((sortedEmb S tn1).val + v - (sortedEmb S tn).val) % v
      have hstep_lo : 1 ≤ step := hsb.1
      have hstep_hi : step ≤ g := hsb.2
      refine ⟨delta + step, by omega, by rw [Nat.succ_mul]; omega, ?_⟩
      rw [← htn1_eq]
      have hmod_step : (sortedEmb S tn1).val = ((sortedEmb S tn).val + step) % v := by
        have h1 := (sortedEmb S tn1).isLt
        have h2 := (sortedEmb S tn).isLt
        change (sortedEmb S tn1).val =
          ((sortedEmb S tn).val + ((sortedEmb S tn1).val + v - (sortedEmb S tn).val) % v) % v
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hx : (sortedEmb S tn).val + ((sortedEmb S tn1).val + v - (sortedEmb S tn).val) =
            (sortedEmb S tn1).val + v := by omega
        rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
      rw [hmod_step, hpos, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
  rcases hsum s with ⟨delta, hlo, hhi, hpos⟩
  have hdist : cyclicDist v (sortedEmb S t)
      (sortedEmb S ⟨(t.val + s) % S.card, Nat.mod_lt _ hS_pos⟩) = delta :=
    cyclicDist_eq_of_add_mod (le_trans hhi hsg) _ _ hpos
  change s ≤ cyclicDist v _ _ ∧ cyclicDist v _ _ ≤ s * g
  rw [hdist]
  exact ⟨hlo, hhi⟩

/-- In a cyclic graph on Fin v (v ≥ 4) containing circAdj v 1 and a disjoint subsetLayerAdj layer
with dense subset S (every interval of length g ≤ 3*a + 1 meets S) and step s with 2*s < S.card,
every cut (T, Tᶜ) with |T| > 3*a and |Tᶜ| > 3*a has at least 3 directed crossing edges. -/
private lemma sturmian_edge_cut_ge_three {v a g s : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (hv4 : 4 ≤ v) (S : Finset (Fin v))
    (hS_dense : ∀ j : ℕ, j < v → ∃ d : ℕ, d < g ∧ (⟨(j + d) % v, Nat.mod_lt _ (by omega)⟩ : Fin v) ∈ S)
    (hg_le : g ≤ 3 * a + 1) (hs_pos : 1 ≤ s) (hs_card : 2 * s < S.card)
    (hcyc : ∀ x y : Fin v, circAdj v 1 x y → G.Adj x y)
    (hlayer : ∀ x y : Fin v, subsetLayerAdj (sortedEmb S) s x y → G.Adj x y)
    (hdisj : ∀ x y : Fin v, subsetLayerAdj (sortedEmb S) s x y → ¬circAdj v 1 x y)
    (T : Finset (Fin v)) (hT_lo : 3 * a < T.card) (hTc_lo : 3 * a < Tᶜ.card) :
    3 ≤ (Finset.univ.filter fun p : Fin v × Fin v => p.1 ∈ T ∧ p.2 ∈ Tᶜ ∧ G.Adj p.1 p.2).card := by
  classical
  have hv_pos : 0 < v := by omega
  let nxt : Fin v → Fin v := fun u => ⟨(u.val + 1) % v, Nat.mod_lt _ hv_pos⟩
  have hnxt_inj : Function.Injective nxt := by
    intro u w h
    have hv := congrArg Fin.val h
    change (u.val + 1) % v = (w.val + 1) % v at hv
    have hu := u.isLt; have hw := w.isLt
    apply Fin.ext
    by_cases h1 : u.val + 1 < v <;> by_cases h2 : w.val + 1 < v
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, show w.val + 1 = v by omega, Nat.mod_self] at hv; omega
    · rw [show u.val + 1 = v by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
    · omega
  let Efwd := T.filter fun u => nxt u ∈ Tᶜ
  let Ebwd := Tᶜ.filter fun u => nxt u ∈ T
  let cutPairs := Finset.univ.filter fun p : Fin v × Fin v => p.1 ∈ T ∧ p.2 ∈ Tᶜ ∧ G.Adj p.1 p.2
  let Pfwd := Efwd.image fun u => (u, nxt u)
  let Pbwd := Ebwd.image fun u => (nxt u, u)
  have hPfwd_sub : Pfwd ⊆ cutPairs := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
    have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.1, hu'.2, hcyc u (nxt u) (Or.inl rfl)⟩
  have hPbwd_sub : Pbwd ⊆ cutPairs := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
    have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.2, hu'.1, hcyc (nxt u) u (Or.inr rfl)⟩
  have hDisjFB : Disjoint Pfwd Pbwd := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u2, _, heq⟩
    have hx1 : u1.val = (u2.val + 1) % v := congrArg Fin.val (Prod.mk.inj heq).1.symm
    have hx2 : u2.val = (u1.val + 1) % v := congrArg Fin.val (Prod.mk.inj heq).2
    have hlt1 := u1.isLt; have hlt2 := u2.isLt
    by_cases ha1 : u1.val + 1 < v <;> by_cases ha2 : u2.val + 1 < v
    · rw [Nat.mod_eq_of_lt ha1] at hx2; rw [Nat.mod_eq_of_lt ha2] at hx1; omega
    · rw [Nat.mod_eq_of_lt ha1] at hx2
      rw [show u2.val + 1 = v by omega, Nat.mod_self] at hx1; omega
    · rw [show u1.val + 1 = v by omega, Nat.mod_self] at hx2
      rw [Nat.mod_eq_of_lt ha2] at hx1; omega
    · rw [show u1.val + 1 = v by omega, Nat.mod_self] at hx2
      rw [show u2.val + 1 = v by omega, Nat.mod_self] at hx1; omega
  have hPfwd_card : Pfwd.card = Efwd.card :=
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
  have hPbwd_card : Pbwd.card = Ebwd.card :=
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  have hwalk_all : ∀ (Q : Finset (Fin v)), Q.Nonempty → (∀ u ∈ Q, nxt u ∈ Q) → Q = Finset.univ := by
    intro Q ⟨u0, hu0⟩ hcl
    have hind : ∀ d : ℕ, (⟨(u0.val + d) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) ∈ Q := by
      intro d
      induction d with
      | zero => simpa [Nat.mod_eq_of_lt u0.isLt] using hu0
      | succ d ih =>
        have hstep := hcl _ ih
        have heq : nxt ⟨(u0.val + d) % v, Nat.mod_lt _ hv_pos⟩ =
            ⟨(u0.val + (d + 1)) % v, Nat.mod_lt _ hv_pos⟩ := by
          apply Fin.ext
          change ((u0.val + d) % v + 1) % v = (u0.val + (d + 1)) % v
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rwa [heq] at hstep
    ext w
    simp only [Finset.mem_univ, iff_true]
    have hw := hind ((w.val + v - u0.val) % v)
    have heq : (⟨(u0.val + (w.val + v - u0.val) % v) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) = w := by
      apply Fin.ext
      change (u0.val + (w.val + v - u0.val) % v) % v = w.val
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hx : u0.val + (w.val + v - u0.val) = w.val + v := by have := u0.isLt; have := w.isLt; omega
      rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
    rwa [heq] at hw
  have hEfwd_pos : 1 ≤ Efwd.card := by
    refine Finset.card_pos.mpr ?_
    by_contra hne
    have hempty : Efwd = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hcl : ∀ u ∈ T, nxt u ∈ T := by
      intro u hu
      by_contra hnot
      have hm : u ∈ Efwd := Finset.mem_filter.mpr ⟨hu, Finset.mem_compl.mpr hnot⟩
      rw [hempty] at hm; exact Finset.notMem_empty u hm
    have hTU := hwalk_all T (Finset.card_pos.mp (by omega)) hcl
    have hTc0 : Tᶜ.card = 0 := by rw [hTU, Finset.compl_univ, Finset.card_empty]
    omega
  have hEbwd_pos : 1 ≤ Ebwd.card := by
    refine Finset.card_pos.mpr ?_
    by_contra hne
    have hempty : Ebwd = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hcl : ∀ u ∈ Tᶜ, nxt u ∈ Tᶜ := by
      intro u hu
      by_contra hnot
      have hm : u ∈ Ebwd := Finset.mem_filter.mpr ⟨hu, by simpa using hnot⟩
      rw [hempty] at hm; exact Finset.notMem_empty u hm
    have hTcU := hwalk_all Tᶜ (Finset.card_pos.mp (by omega)) hcl
    have hT0 : T.card = 0 := by
      have : T = ∅ := by rw [← compl_compl T, hTcU, Finset.compl_univ]
      rw [this, Finset.card_empty]
    omega
  by_cases hbig : 2 ≤ Efwd.card ∨ 2 ≤ Ebwd.card
  · have hle : (Pfwd ∪ Pbwd).card ≤ cutPairs.card :=
      Finset.card_le_card (Finset.union_subset hPfwd_sub hPbwd_sub)
    rw [Finset.card_union_of_disjoint hDisjFB, hPfwd_card, hPbwd_card] at hle
    change 3 ≤ cutPairs.card
    omega
  · push Not at hbig
    have hEf1 : Efwd.card = 1 := by omega
    have hEb1 : Ebwd.card = 1 := by omega
    obtain ⟨uOut, huOut_eq⟩ := Finset.card_eq_one.mp hEf1
    obtain ⟨uIn, huIn_eq⟩ := Finset.card_eq_one.mp hEb1
    have huOut_mem : uOut ∈ Efwd := by rw [huOut_eq]; exact Finset.mem_singleton_self _
    have huIn_mem : uIn ∈ Ebwd := by rw [huIn_eq]; exact Finset.mem_singleton_self _
    have huOut_uniq : ∀ u ∈ T, nxt u ∈ Tᶜ → u = uOut := fun u h1 h2 =>
      Finset.mem_singleton.mp (huOut_eq ▸ Finset.mem_filter.mpr ⟨h1, h2⟩)
    have huIn_uniq : ∀ u ∈ Tᶜ, nxt u ∈ T → u = uIn := fun u h1 h2 =>
      Finset.mem_singleton.mp (huIn_eq ▸ Finset.mem_filter.mpr ⟨h1, h2⟩)
    -- Show T is a single cyclic arc starting at j0 = nxt uIn
    let j0 : Fin v := nxt uIn
    have hj0_mem : j0 ∈ T := (Finset.mem_filter.mp huIn_mem).2
    have hout_mem : nxt uOut ∈ Tᶜ := (Finset.mem_filter.mp huOut_mem).2
    have harc_mem : ∀ (Q : Finset (Fin v)) (q0 q1 : Fin v),
        q0 ∈ Q → (∀ u ∈ Q, nxt u ∉ Q → u = q1) →
        ∀ d : ℕ, (∀ r < d, (⟨(q0.val + r) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) ≠ q1) →
        (⟨(q0.val + d) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) ∈ Q := by
      intro Q q0 q1 hq0 huniq d
      induction d with
      | zero => intro _; simpa [Nat.mod_eq_of_lt q0.isLt] using hq0
      | succ d ih =>
        intro hall
        have hd_mem := ih (fun r hr => hall r (by omega))
        have hd_ne : (⟨(q0.val + d) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) ≠ q1 := hall d (by omega)
        have hstep : nxt ⟨(q0.val + d) % v, Nat.mod_lt _ hv_pos⟩ ∈ Q := by
          by_contra hnot
          exact hd_ne (huniq _ hd_mem hnot)
        have heq : nxt ⟨(q0.val + d) % v, Nat.mod_lt _ hv_pos⟩ =
            ⟨(q0.val + (d + 1)) % v, Nat.mod_lt _ hv_pos⟩ := by
          apply Fin.ext
          change ((q0.val + d) % v + 1) % v = (q0.val + (d + 1)) % v
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rwa [heq] at hstep
    let L1 : ℕ := (uOut.val + v - j0.val) % v
    have hL1_lt : L1 < v := Nat.mod_lt _ hv_pos
    have hadd_sub : ∀ x : Fin v, (j0.val + (x.val + v - j0.val) % v) % v = x.val := by
      intro x
      rw [Nat.add_mod j0.val ((x.val + v - j0.val) % v), Nat.mod_mod (x.val + v - j0.val), ← Nat.add_mod j0.val]
      have hx : j0.val + (x.val + v - j0.val) = x.val + v := by
        have := j0.isLt; have := x.isLt; omega
      rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    have hstep_uOut : (j0.val + L1) % v = uOut.val := hadd_sub uOut
    have hstep_k0 : (j0.val + (L1 + 1)) % v = (nxt uOut).val := by
      change (j0.val + (L1 + 1)) % v = (uOut.val + 1) % v
      rw [← hstep_uOut, Nat.add_mod ((j0.val + L1) % v), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hT_eq_arc : ∀ x : Fin v, x ∈ T ↔ (x.val + v - j0.val) % v ≤ L1 := by
      have hsub1 : ∀ d ≤ L1, (⟨(j0.val + d) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) ∈ T := by
        intro d hd
        refine harc_mem T j0 uOut hj0_mem (fun u hu hnt => huOut_uniq u hu (Finset.mem_compl.mpr hnt)) d ?_
        intro r hr heq
        have hv1 : (j0.val + r) % v = uOut.val := congrArg Fin.val heq
        have hr_eq : ((j0.val + r) % v + v - j0.val) % v = r := by
          rw [show (j0.val + r) % v + v - j0.val = (j0.val + r) % v + (v - j0.val) by have := j0.isLt; omega]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hx : j0.val + r + (v - j0.val) = r + v := by have := j0.isLt; omega
          rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hv1] at hr_eq
        change L1 = r at hr_eq
        omega
      let k0 : Fin v := nxt uOut
      have hsub2 : ∀ d : ℕ, d < v - (L1 + 1) →
          (⟨(k0.val + d) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) ∈ Tᶜ := by
        intro d hd
        refine harc_mem Tᶜ k0 uIn hout_mem (fun u hu hnt =>
          huIn_uniq u hu (by simpa using hnt)) d ?_
        intro r hr heq
        have hv1 : (k0.val + r) % v = uIn.val := congrArg Fin.val heq
        have hstep1 : (j0.val + (L1 + 1)) % v = k0.val := hstep_k0
        have hval_uIn : (j0.val + (L1 + 1 + r)) % v = uIn.val := by
          rw [← hv1, ← hstep1, Nat.add_mod ((j0.val + (L1 + 1)) % v), Nat.mod_mod, ← Nat.add_mod]
          exact congrArg (· % v) (by omega)
        have hval_j0 : (j0.val + (L1 + 1 + r + 1)) % v = j0.val := by
          change (j0.val + (L1 + 1 + r + 1)) % v = (uIn.val + 1) % v
          rw [← hval_uIn, Nat.add_mod ((j0.val + (L1 + 1 + r)) % v), Nat.mod_mod, ← Nat.add_mod]
          exact congrArg (· % v) (by omega)
        have hsum_eq : (L1 + 1 + r + 1) % v = 0 := by
          have hmod_lt : (L1 + 1 + r + 1) % v < v := Nat.mod_lt _ hv_pos
          have hj := j0.isLt
          have h2 : (j0.val + (L1 + 1 + r + 1) % v) % v = j0.val := by
            rw [Nat.add_mod j0.val ((L1 + 1 + r + 1) % v), Nat.mod_mod (L1 + 1 + r + 1), ← Nat.add_mod j0.val]
            exact hval_j0
          by_cases hlt : j0.val + (L1 + 1 + r + 1) % v < v
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        rw [Nat.mod_eq_of_lt (by omega)] at hsum_eq
        omega
      intro x
      let d := (x.val + v - j0.val) % v
      have hd_lt : d < v := Nat.mod_lt _ hv_pos
      have hx_eq : x = ⟨(j0.val + d) % v, Nat.mod_lt _ hv_pos⟩ :=
        Fin.ext (hadd_sub x).symm
      constructor
      · intro hxT
        by_contra hgt
        push Not at hgt
        have hstep1 : (j0.val + (L1 + 1)) % v = k0.val := hstep_k0
        have hx_k : x = ⟨(k0.val + (d - (L1 + 1))) % v, Nat.mod_lt _ hv_pos⟩ := by
          rw [hx_eq]; apply Fin.ext
          change (j0.val + d) % v = (k0.val + (d - (L1 + 1))) % v
          calc (j0.val + d) % v
              = (j0.val + ((L1 + 1) + (d - (L1 + 1)))) % v :=
                congrArg (fun t => (j0.val + t) % v) (Nat.add_sub_cancel' hgt).symm
            _ = ((j0.val + (L1 + 1)) + (d - (L1 + 1))) % v := congrArg (· % v) (by omega)
            _ = ((j0.val + (L1 + 1)) % v + (d - (L1 + 1))) % v := Nat.mod_add_mod _ _ _ |>.symm
            _ = (k0.val + (d - (L1 + 1))) % v := by rw [hstep1]
        have hc := hsub2 (d - (L1 + 1)) (by omega)
        rw [← hx_k] at hc
        exact Finset.mem_compl.mp hc hxT
      · intro hle
        rw [hx_eq]
        exact hsub1 d hle
    -- Both T and Tᶜ contain an element of S by hS_dense
    have hT_card_eq : T.card = L1 + 1 := by
      have hbij : T = (Finset.range (L1 + 1)).image (fun d => (⟨(j0.val + d) % v, Nat.mod_lt _ hv_pos⟩ : Fin v)) := by
        ext x
        rw [hT_eq_arc x]
        constructor
        · intro hle
          refine Finset.mem_image.mpr ⟨(x.val + v - j0.val) % v, Finset.mem_range.mpr (by omega), ?_⟩
          exact Fin.ext (hadd_sub x)
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
          have hd_lt : d ≤ L1 := by have := Finset.mem_range.mp hd; omega
          change ((j0.val + d) % v + v - j0.val) % v ≤ L1
          have heq : ((j0.val + d) % v + v - j0.val) % v = d := by
            rw [show (j0.val + d) % v + v - j0.val = (j0.val + d) % v + (v - j0.val) by have := j0.isLt; omega]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hx : j0.val + d + (v - j0.val) = d + v := by have := j0.isLt; omega
            rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [heq]; exact hd_lt
      rw [hbij, Finset.card_image_of_injOn]
      · simp
      · intro d1 hd1 d2 hd2 heq
        have h1 : d1 < v := by have := Finset.mem_range.mp hd1; omega
        have h2 : d2 < v := by have := Finset.mem_range.mp hd2; omega
        have hv1 : (j0.val + d1) % v = (j0.val + d2) % v := congrArg Fin.val heq
        have hj := j0.isLt
        by_cases ha1 : j0.val + d1 < v <;> by_cases ha2 : j0.val + d2 < v
        · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv1; omega
        · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha2] at hv1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv1; omega
    let A : Finset (Fin S.card) := Finset.univ.filter fun t => sortedEmb S t ∈ T
    have hA_ne : A.Nonempty := by
      obtain ⟨d, hd, hmem⟩ := hS_dense j0.val j0.isLt
      obtain ⟨t, ht⟩ := (sortedEmb_range S _).mpr hmem
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [ht, hT_eq_arc]
      have hd_le : d ≤ L1 := by omega
      change ((j0.val + d) % v + v - j0.val) % v ≤ L1
      have heq : ((j0.val + d) % v + v - j0.val) % v = d := by
        rw [show (j0.val + d) % v + v - j0.val = (j0.val + d) % v + (v - j0.val) by have := j0.isLt; omega]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hx : j0.val + d + (v - j0.val) = d + v := by have := j0.isLt; omega
        rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [heq]; exact hd_le
    have hAc_ne : Aᶜ.Nonempty := by
      let k0 : Fin v := nxt uOut
      obtain ⟨d, hd, hmem⟩ := hS_dense k0.val k0.isLt
      obtain ⟨t, ht⟩ := (sortedEmb_range S _).mpr hmem
      refine ⟨t, Finset.mem_compl.mpr ?_⟩
      intro hmemA
      have hmemT : sortedEmb S t ∈ T := (Finset.mem_filter.mp hmemA).2
      rw [ht, hT_eq_arc] at hmemT
      have hTc_card : Tᶜ.card = v - (L1 + 1) := by
        have := Finset.card_add_card_compl T; rw [Fintype.card_fin] at this; omega
      have hstep1 : (j0.val + (L1 + 1)) % v = k0.val := hstep_k0
      have hval : (k0.val + d) % v = (j0.val + (L1 + 1 + d)) % v := by
        rw [← hstep1, Nat.add_mod ((j0.val + (L1 + 1)) % v), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have heq : (((k0.val + d) % v) + v - j0.val) % v = L1 + 1 + d := by
        rw [hval]
        rw [show (j0.val + (L1 + 1 + d)) % v + v - j0.val =
            (j0.val + (L1 + 1 + d)) % v + (v - j0.val) by have := j0.isLt; omega]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hx : j0.val + (L1 + 1 + d) + (v - j0.val) = (L1 + 1 + d) + v := by have := j0.isLt; omega
        rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      change (((k0.val + d) % v) + v - j0.val) % v ≤ L1 at hmemT
      rw [heq] at hmemT
      omega
    -- Any nonempty proper subset of Fin m that is a cyclic interval (or whose complement is a linear interval)
    -- has a step-s crossing edge when 2*s < m.
    have hex_cross_interval : ∀ (B : Finset (Fin S.card)), B.Nonempty → Bᶜ.Nonempty →
        (∀ t1 t2 t3 : Fin S.card, t1 ≤ t2 → t2 ≤ t3 → t1 ∈ B → t3 ∈ B → t2 ∈ B) →
        ∃ t : Fin S.card,
          (t ∈ B ∧ (⟨(t.val + s) % S.card, Nat.mod_lt _ (by omega)⟩ : Fin S.card) ∈ Bᶜ) ∨
          (t ∈ Bᶜ ∧ (⟨(t.val + s) % S.card, Nat.mod_lt _ (by omega)⟩ : Fin S.card) ∈ B) := by
      intro B hB hBc hconv
      let m := S.card
      let t_lo := B.min' hB
      let t_hi := B.max' hB
      have hB_iff : ∀ t : Fin m, t ∈ B ↔ t_lo.val ≤ t.val ∧ t.val ≤ t_hi.val := by
        intro t
        constructor
        · intro ht; exact ⟨Finset.min'_le B t ht, Finset.le_max' B t ht⟩
        · rintro ⟨h1, h2⟩
          exact hconv t_lo t t_hi h1 h2 (Finset.min'_mem B hB) (Finset.max'_mem B hB)
      have hlo_le_hi : t_lo.val ≤ t_hi.val := (hB_iff t_lo).mp (Finset.min'_mem B hB) |>.2
      by_cases hfit : t_hi.val + s < m ∨ (m ≤ t_hi.val + s ∧ t_hi.val + s - m < t_lo.val)
      · refine ⟨t_hi, Or.inl ⟨Finset.max'_mem B hB, Finset.mem_compl.mpr ?_⟩⟩
        rw [hB_iff]
        have hhi_lt := t_hi.isLt
        rcases hfit with h1 | ⟨hge, h2⟩
        · change ¬(t_lo.val ≤ (t_hi.val + s) % m ∧ (t_hi.val + s) % m ≤ t_hi.val)
          rw [Nat.mod_eq_of_lt h1]; omega
        · change ¬(t_lo.val ≤ (t_hi.val + s) % m ∧ (t_hi.val + s) % m ≤ t_hi.val)
          have h2s : 2 * s < m := hs_card
          have hsub_lt : t_hi.val + s - m < m := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]; omega
      · push Not at hfit
        have hge_m : m ≤ t_hi.val + s := hfit.1
        have hle_lo : t_lo.val ≤ t_hi.val + s - m := hfit.2 hge_m
        -- Here m ≤ t_hi + s and t_lo ≤ t_hi + s - m, so |B| > m - s > s,
        -- hence t_prev = (t_lo + m - 1) % m ∈ Bᶜ and (t_prev + s) % m = t_lo + s - 1 ∈ B.
        have hlo_hi_gap : s ≤ t_hi.val - t_lo.val + 1 := by omega
        let t_prev : Fin m := ⟨(t_lo.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        have hprev_out : t_prev ∈ Bᶜ := by
          refine Finset.mem_compl.mpr ?_
          rw [hB_iff]
          have hlo_lt := t_lo.isLt
          by_cases h0 : t_lo.val = 0
          · have hv1 : t_prev.val = m - 1 := by
              change (t_lo.val + m - 1) % m = m - 1
              rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
            have hhi_lt_m : t_hi.val < m - 1 := by
              by_contra hge
              have hhi_eq : t_hi.val = m - 1 := by have := t_hi.isLt; omega
              obtain ⟨z, hz⟩ := hBc
              have hz_in : z ∈ B := (hB_iff z).mpr ⟨by omega, by omega⟩
              exact Finset.mem_compl.mp hz hz_in
            omega
          · have hv1 : t_prev.val = t_lo.val - 1 := by
              change (t_lo.val + m - 1) % m = t_lo.val - 1
              have hx : t_lo.val + m - 1 = (t_lo.val - 1) + m := by omega
              rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        have hnext_in : (⟨(t_prev.val + s) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ B := by
          rw [hB_iff]
          have hval : (t_prev.val + s) % m = t_lo.val + s - 1 := by
            change ((t_lo.val + m - 1) % m + s) % m = t_lo.val + s - 1
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hx : t_lo.val + m - 1 + s = (t_lo.val + s - 1) + m := by omega
            rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          change t_lo.val ≤ (t_prev.val + s) % m ∧ (t_prev.val + s) % m ≤ t_hi.val
          rw [hval]; omega
        exact ⟨t_prev, Or.inr ⟨hprev_out, hnext_in⟩⟩
    have hex_layer_edge : ∃ p : Fin v × Fin v,
        p.1 ∈ T ∧ p.2 ∈ Tᶜ ∧ subsetLayerAdj (sortedEmb S) s p.1 p.2 := by
      have hconv_case : (∀ t1 t2 t3 : Fin S.card, t1 ≤ t2 → t2 ≤ t3 → t1 ∈ A → t3 ∈ A → t2 ∈ A) ∨
          (∀ t1 t2 t3 : Fin S.card, t1 ≤ t2 → t2 ≤ t3 → t1 ∈ Aᶜ → t3 ∈ Aᶜ → t2 ∈ Aᶜ) := by
        by_cases hwrap : j0.val + L1 < v
        · left
          intro t1 t2 t3 h12 h23 ht1 ht3
          have hm1 : sortedEmb S t1 ∈ T := (Finset.mem_filter.mp ht1).2
          have hm3 : sortedEmb S t3 ∈ T := (Finset.mem_filter.mp ht3).2
          rw [hT_eq_arc] at hm1 hm3
          have hiff_lin : ∀ x : Fin v, ((x.val + v - j0.val) % v ≤ L1) ↔
              j0.val ≤ x.val ∧ x.val ≤ j0.val + L1 := by
            intro x; have hx := x.isLt; have hj := j0.isLt
            by_cases hge : j0.val ≤ x.val
            · have hx1 : (x.val + v - j0.val) % v = x.val - j0.val := by
                have hy : x.val + v - j0.val = (x.val - j0.val) + v := by omega
                rw [hy, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hx1]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hiff_lin] at hm1 hm3
          have hle12 : (sortedEmb S t1).val ≤ (sortedEmb S t2).val := (sortedEmb S).monotone h12
          have hle23 : (sortedEmb S t2).val ≤ (sortedEmb S t3).val := (sortedEmb S).monotone h23
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT_eq_arc _).mpr ((hiff_lin _).mpr ⟨by omega, by omega⟩)⟩
        · right
          intro t1 t2 t3 h12 h23 ht1 ht3
          have hm1 : sortedEmb S t1 ∉ T := fun h => Finset.mem_compl.mp ht1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hm3 : sortedEmb S t3 ∉ T := fun h => Finset.mem_compl.mp ht3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hT_eq_arc] at hm1 hm3
          have hlo_wrap : j0.val + L1 - v < j0.val := by omega
          have hiff_comp : ∀ x : Fin v, ¬((x.val + v - j0.val) % v ≤ L1) ↔
              j0.val + L1 - v < x.val ∧ x.val < j0.val := by
            intro x; have hx := x.isLt; have hj := j0.isLt
            by_cases hge : j0.val ≤ x.val
            · have hx1 : (x.val + v - j0.val) % v = x.val - j0.val := by
                have hy : x.val + v - j0.val = (x.val - j0.val) + v := by omega
                rw [hy, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hx1]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hiff_comp] at hm1 hm3
          have hle12 : (sortedEmb S t1).val ≤ (sortedEmb S t2).val := (sortedEmb S).monotone h12
          have hle23 : (sortedEmb S t2).val ≤ (sortedEmb S t3).val := (sortedEmb S).monotone h23
          refine Finset.mem_compl.mpr fun hmemA => ?_
          have hm2 := (hT_eq_arc _).mp (Finset.mem_filter.mp hmemA).2
          exact ((hiff_comp _).mpr ⟨by omega, by omega⟩) hm2
      rcases hconv_case with hconvA | hconvAc
      · obtain ⟨t, ht⟩ := hex_cross_interval A hA_ne hAc_ne hconvA
        let t' : Fin S.card := ⟨(t.val + s) % S.card, Nat.mod_lt _ (by omega)⟩
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(sortedEmb S t, sortedEmb S t'),
            (Finset.mem_filter.mp h1).2,
            Finset.mem_compl.mpr fun h => Finset.mem_compl.mp h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
            ⟨t, Or.inl ⟨rfl, rfl⟩⟩⟩
        · exact ⟨(sortedEmb S t', sortedEmb S t),
            (Finset.mem_filter.mp h2).2,
            Finset.mem_compl.mpr fun h => Finset.mem_compl.mp h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
            ⟨t, Or.inr ⟨rfl, rfl⟩⟩⟩
      · obtain ⟨t, ht⟩ := hex_cross_interval Aᶜ hAc_ne (by simpa using hA_ne) hconvAc
        let t' : Fin S.card := ⟨(t.val + s) % S.card, Nat.mod_lt _ (by omega)⟩
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [compl_compl] at h2
          exact ⟨(sortedEmb S t', sortedEmb S t),
            (Finset.mem_filter.mp h2).2,
            Finset.mem_compl.mpr fun h => Finset.mem_compl.mp h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
            ⟨t, Or.inr ⟨rfl, rfl⟩⟩⟩
        · rw [compl_compl] at h1
          exact ⟨(sortedEmb S t, sortedEmb S t'),
            (Finset.mem_filter.mp h1).2,
            Finset.mem_compl.mpr fun h => Finset.mem_compl.mp h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
            ⟨t, Or.inl ⟨rfl, rfl⟩⟩⟩
    obtain ⟨pe, hpeT, hpeTc, hpeL⟩ := hex_layer_edge
    have hpe_mem : pe ∈ cutPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeT, hpeTc, hlayer pe.1 pe.2 hpeL⟩
    have hpe_not : pe ∉ Pfwd ∪ Pbwd := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨u, _, heq⟩
        rw [← heq] at hpeL
        exact hdisj u (nxt u) hpeL (Or.inl rfl)
      · rcases Finset.mem_image.mp h2 with ⟨u, _, heq⟩
        rw [← heq] at hpeL
        exact hdisj (nxt u) u hpeL (Or.inr rfl)
    have hsub : insert pe (Pfwd ∪ Pbwd) ⊆ cutPairs :=
      Finset.insert_subset hpe_mem (Finset.union_subset hPfwd_sub hPbwd_sub)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hpe_not, Finset.card_union_of_disjoint hDisjFB,
        hPfwd_card, hPbwd_card] at hle
    change 3 ≤ cutPairs.card
    omega

/-- Complete parameters and construction of a periodic-block Sturmian interior graph
for any rational ratio b/a (1 ≤ a < b) and any block count k with root blocks having
no two adjacent blocks (mod k). -/
private structure SturmianInterior (a b k : ℕ) (rootBlocks : Finset (Fin k)) where
  graph : SimpleGraph (Fin (k * a))
  decAdj : DecidableRel graph.Adj
  connected : graph.Connected
  contains_cycle : ∀ x y : Fin (k * a), circAdj (k * a) 1 x y → graph.Adj x y
  weight : Fin (k * a) → Fin (k * a) → ℝ
  weight_zero : ∀ u x, ¬graph.Adj u x → weight u x = 0
  weight_pos : ∀ u x, graph.Adj u x → 0 < weight u x
  weight_symm : ∀ u x, graph.Adj u x → weight u x + weight x u = 1
  weight_sum : ∀ u : Fin (k * a),
    (if ∃ blk ∈ rootBlocks, u.val = blk.val * a then (1 : ℝ) else 0) +
      ∑ x : Fin (k * a), weight u x = (b : ℝ) / (a : ℝ)
  deg_le : ∀ u : Fin (k * a), (Finset.univ.filter (fun x => graph.Adj u x)).card ≤
    2 * ((b - a) / a) + 4
  short_chord : ∀ x y : Fin (k * a), graph.Adj x y →
    cyclicDist (k * a) x y ≤ 3 * a * ((b - a) / a + 2)
  edge_cut_ge_three : ∀ T : Finset (Fin (k * a)), 3 * a < T.card → 3 * a < Tᶜ.card →
    3 ≤ (Finset.univ.filter fun p : Fin (k * a) × Fin (k * a) =>
      p.1 ∈ T ∧ p.2 ∈ Tᶜ ∧ graph.Adj p.1 p.2).card

private instance {a b k : ℕ} {rb : Finset (Fin k)} (I : SturmianInterior a b k rb) : DecidableRel I.graph.Adj := I.decAdj

/-- Explicit construction of SturmianInterior whenever k is sufficiently large and
no two blocks in rootBlocks are adjacent (mod k). -/
private lemma exists_sturmianInterior {a b k : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (rootBlocks : Finset (Fin k))
    (hk : k ≥ 12 * ((b - a) / a + 2) + 12)
    (hno_adj : ∀ b1 ∈ rootBlocks, ∀ b2 ∈ rootBlocks,
      b2.val ≠ (b1.val + 1) % k)
    (hcard_lt : 2 * rootBlocks.card < k) :
    Nonempty (SturmianInterior a b k rootBlocks) := by
  set q := (b - a) / a
  set rrem := (b - a) % a
  set v := k * a
  set Dmax := 3 * a * (q + 2)
  have hba : b - a = q * a + rrem := (Nat.div_add_mod' (b - a) a).symm
  have hrlt : rrem < a := Nat.mod_lt (b - a) (by omega)
  have hDmax_def : Dmax = 3 * a * (q + 2) := rfl
  have hv_def : v = k * a := rfl
  have hq_def : q = (b - a) / a := rfl
  have hv_gt : 2 * Dmax < v := by
    rw [hDmax_def, hv_def]
    have h12 : 12 * (q + 2) ≤ k := by rw [hq_def]; omega
    calc
      2 * (3 * a * (q + 2)) = (6 * (q + 2)) * a := by ring
      _ < k * a := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hv_pos : 0 < v := by omega
  haveI : Nonempty (Fin v) := ⟨⟨0, hv_pos⟩⟩
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hba_real : (b : ℝ) / (a : ℝ) = 1 + (q : ℝ) + (rrem : ℝ) / (a : ℝ) := by
    have hb_eq : (b : ℝ) = (a : ℝ) + (q : ℝ) * (a : ℝ) + (rrem : ℝ) := by
      have : b = a + q * a + rrem := by omega
      exact_mod_cast this
    rw [hb_eq]; field_simp [ha_pos.ne']
  -- Helper: cycle graph connectivity
  have hcycle_conn : ∀ G : SimpleGraph (Fin v),
      (∀ x y : Fin v, circAdj v 1 x y → G.Adj x y) → G.Connected := by
    intro G hcyc
    have hreach_zero : ∀ m : ℕ, (hm : m < v) → G.Reachable ⟨0, hv_pos⟩ ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        have hstep : G.Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ :=
          hcyc _ _ (Or.inl (by change m + 1 = (m + 1) % v; exact (Nat.mod_eq_of_lt hm).symm))
        exact (ih (by omega)).trans hstep.reachable
    exact ⟨fun x y => (hreach_zero x.val x.isLt).symm.trans (hreach_zero y.val y.isLt)⟩
  -- Helper: isRoot predicate on Fin v
  let isRoot : Fin v → Prop := fun u => ∃ blk ∈ rootBlocks, u.val = blk.val * a
  have hdecRoot : DecidablePred isRoot := fun u => inferInstanceAs (Decidable (∃ blk ∈ rootBlocks, _))
  letI : DecidablePred isRoot := hdecRoot
  have hlt_blk : ∀ (blk : Fin k) (i : ℕ), i < a → blk.val * a + i < v := by
    intro blk i hi
    rw [hv_def]
    have h1 : blk.val * a + i < (blk.val + 1) * a := by
      calc blk.val * a + i < blk.val * a + a := Nat.add_lt_add_left hi _
        _ = (blk.val + 1) * a := by ring
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right a blk.isLt)
  have hroot_block_iff : ∀ (blk : Fin k) (i : ℕ) (hi : i < a),
      isRoot ⟨blk.val * a + i, hlt_blk blk i hi⟩ ↔ (i = 0 ∧ blk ∈ rootBlocks) := by
    intro blk i hi
    constructor
    · rintro ⟨blk', hmem', heq⟩
      have hval : blk.val * a + i = blk'.val * a := heq
      have hdiv : blk.val = blk'.val := by
        have h1 : (i + blk.val * a) / a = (blk'.val * a) / a := by
          simpa [add_comm] using congrArg (· / a) hval
        rw [Nat.add_mul_div_right i blk.val ha, Nat.div_eq_of_lt hi, zero_add,
            Nat.mul_div_cancel blk'.val ha] at h1
        exact h1
      have hmod : i = 0 := by
        have h1 : (blk.val * a + i) % a = (blk'.val * a) % a := congrArg (· % a) hval
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mul_mod_left] at h1
        exact h1
      have : blk' = blk := Fin.ext hdiv.symm
      subst this
      exact ⟨hmod, hmem'⟩
    · rintro ⟨rfl, hmem⟩
      exact ⟨blk, hmem, by simp⟩
  -- Build by cases on rrem = 0 vs rrem > 0
  by_cases hrem : rrem = 0
  · -- Case rrem = 0: q ≥ 1, constant cycle weights 1/2
    have hq1 : 1 ≤ q := by
      have : q * a = b - a := by omega
      have hpos : 0 < q * a := by omega
      exact Nat.pos_of_mul_pos_right hpos
    let S : Finset (Fin v) := Finset.univ.filter (fun u => ¬isRoot u)
    -- Every interval of length 2 contains an element of S
    have hS_dense : ∀ j : ℕ, j < v → ∃ d : ℕ, d < 2 ∧ (⟨(j + d) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) ∈ S := by
      intro j hj
      by_cases h0 : ¬isRoot ⟨j, hj⟩
      · refine ⟨0, by omega, ?_⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, add_zero, Nat.mod_eq_of_lt hj]
        exact h0
      · push_neg at h0
        rcases h0 with ⟨blk, hmem, heq⟩
        refine ⟨1, by omega, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro h1
        rcases h1 with ⟨blk', hmem', heq'⟩
        dsimp only at heq heq'
        by_cases ha1 : a = 1
        · have hnext : blk'.val = (blk.val + 1) % k := by
            have hv1 : v = k := by rw [hv_def, ha1, mul_one]
            rw [heq, ha1, mul_one, mul_one, hv1] at heq'
            exact heq'.symm
          exact hno_adj blk hmem blk' hmem' hnext
        · have ha2 : 2 ≤ a := by omega
          have hlt1 : j + 1 < v := by
            rw [hv_def, heq]; have := blk.isLt; nlinarith
          rw [Nat.mod_eq_of_lt hlt1, heq] at heq'
          have hmod := congrArg (· % a) heq'
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < a), Nat.mul_mod_left] at hmod
          omega
    have hS_card : 2 * (q + 1) < S.card := by
      have hcomp : Sᶜ = Finset.univ.filter isRoot := by ext u; simp [S]
      have hrcard : (Finset.univ.filter isRoot).card = rootBlocks.card := by
        have hbij : Finset.univ.filter isRoot =
            rootBlocks.image (fun blk : Fin k => (⟨blk.val * a, by rw [hv_def]; have := blk.isLt; nlinarith⟩ : Fin v)) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, isRoot, Fin.ext_iff]
          constructor
          · rintro ⟨blk, hmem, heq⟩; exact ⟨blk, hmem, heq.symm⟩
          · rintro ⟨blk, hmem, heq⟩; exact ⟨blk, hmem, heq.symm⟩
        rw [hbij, Finset.card_image_of_injective]
        intro b1 b2 h
        have hv1 : b1.val * a = b2.val * a := congrArg Fin.val h
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right ha hv1)
      have hsum_c : S.card + rootBlocks.card = k * a := by
        calc S.card + rootBlocks.card = S.card + Sᶜ.card := by rw [hcomp, hrcard]
          _ = v := by rw [Finset.card_add_card_compl, Fintype.card_fin]
          _ = k * a := hv_def
      have hk1 : 4 * (q + 1) < k := by rw [hq_def]; omega
      have hka : k ≤ k * a := Nat.le_mul_of_pos_right k ha
      nlinarith only [hsum_c, hk1, hka, hcard_lt]
    let G : SimpleGraph (Fin v) := {
      Adj := fun x y => (∃ d ∈ Finset.Icc 1 q, circAdj v d x y) ∨
        subsetLayerAdj (sortedEmb S) (q + 1) x y
      symm := ⟨by
        intro x y h
        rcases h with ⟨d, hd, hca⟩ | hsl
        · exact Or.inl ⟨d, hd, circAdj_symm v d x y hca⟩
        · exact Or.inr (subsetLayerAdj_symm _ _ x y hsl)⟩
      loopless := ⟨by
        intro x h
        rcases h with ⟨d, hd, hca⟩ | hsl
        · simp only [Finset.mem_Icc] at hd
          exact circAdj_irrefl hd.1 (by rw [hDmax_def] at hv_gt; nlinarith) x hca
        · exact subsetLayerAdj_irrefl _ (sortedEmb S).injective (by omega) (by omega) x hsl⟩
    }
    letI : DecidableRel G.Adj := fun x y => inferInstanceAs (Decidable (_ ∨ _))
    have hcyc : ∀ x y : Fin v, circAdj v 1 x y → G.Adj x y := fun x y h =>
      Or.inl ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq1⟩, h⟩
    have hdisj_layers : ∀ x y : Fin v,
        subsetLayerAdj (sortedEmb S) (q + 1) x y →
        ∀ d ∈ Finset.Icc 1 q, ¬circAdj v d x y := by
      intro x y hsl d hd hca
      simp only [Finset.mem_Icc] at hd
      have hv_q : 6 * (q + 2) < v := by rw [hDmax_def] at hv_gt; have : 1 ≤ a := ha; nlinarith only [hv_gt, this]
      have hd_half : d ≤ v / 2 := by omega
      have hcd := circAdj_cyclicDist hd_half x y hca
      have hsg : (q + 1) * 2 ≤ v / 2 := by omega
      rcases hsl with ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hmb := sortedEmb_multi_step_bound S (by omega) hS_dense hsg t
        have : q + 1 ≤ cyclicDist v (sortedEmb S t) _ := hmb.1
        omega
      · have hmb := sortedEmb_multi_step_bound S (by omega) hS_dense hsg t
        rw [cyclicDist_symm] at hcd
        have : q + 1 ≤ cyclicDist v (sortedEmb S t) _ := hmb.1
        omega
    have hdisj_circ : ∀ (d1 d2 : ℕ), d1 ∈ Finset.Icc 1 q → d2 ∈ Finset.Icc 1 q → d1 ≠ d2 →
        ∀ x y : Fin v, ¬(circAdj v d1 x y ∧ circAdj v d2 x y) := by
      intro d1 d2 h1 h2 hne x y ⟨ha1, ha2⟩
      simp only [Finset.mem_Icc] at h1 h2
      have hv_q : 6 * (q + 2) < v := by rw [hDmax_def] at hv_gt; have : 1 ≤ a := ha; nlinarith only [hv_gt, this]
      have hc1 := circAdj_cyclicDist (by omega) x y ha1
      have hc2 := circAdj_cyclicDist (by omega) x y ha2
      omega
    have hdeg_eq : ∀ u : Fin v,
        (Finset.univ.filter (fun x => G.Adj u x)).card =
          2 * q + if isRoot u then 0 else 2 := by
      intro u
      have hv_q : 6 * (q + 2) < v := by rw [hDmax_def] at hv_gt; have : 1 ≤ a := ha; nlinarith only [hv_gt, this]
      let Fc := (Finset.Icc 1 q).biUnion (fun d => Finset.univ.filter (fun x => circAdj v d u x))
      let Fs := Finset.univ.filter (fun x => subsetLayerAdj (sortedEmb S) (q + 1) u x)
      have hEq : Finset.univ.filter (fun x => G.Adj u x) = Fc ∪ Fs := by
        ext x; simp [G, Fc, Fs]
      have hDisjCS : Disjoint Fc Fs := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Fc, Fs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        rcases hx1 with ⟨d, hd, hca⟩
        exact hdisj_layers u x hx2 d hd hca
      have hFc_card : Fc.card = 2 * q := by
        rw [Finset.card_biUnion]
        · calc
            ∑ d ∈ Finset.Icc 1 q, (Finset.univ.filter (fun x => circAdj v d u x)).card
                = ∑ _d ∈ Finset.Icc 1 q, 2 := by
                  refine Finset.sum_congr rfl fun d hd => ?_
                  simp only [Finset.mem_Icc] at hd
                  exact circAdj_card_neighbors hd.1 (by omega) u
            _ = 2 * q := by simp [Nat.card_Icc]; omega
        · intro d1 hd1 d2 hd2 hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          exact hdisj_circ d1 d2 hd1 hd2 hne u x ⟨hx1, hx2⟩
      have hFs_card : Fs.card = if isRoot u then 0 else 2 := by
        by_cases hr : isRoot u
        · simp only [hr, ite_true]
          exact subsetLayerAdj_card_neighbors_of_not_mem (sortedEmb S) (q + 1) u (fun t ht => by
            have hmem : u ∈ S := by rw [ht]; exact Finset.orderEmbOfFin_mem S rfl t
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact hmem hr)
        · simp only [hr, ite_false]
          have hmem : u ∈ S := by simp [S, hr]
          obtain ⟨t, ht⟩ := (sortedEmb_range S u).mpr hmem
          have hFs_eq : Fs = Finset.univ.filter (fun x => subsetLayerAdj (sortedEmb S) (q + 1) (sortedEmb S t) x) := by
            rw [ht]
          rw [hFs_eq]
          exact subsetLayerAdj_card_neighbors_of_mem (sortedEmb S) (sortedEmb S).injective
            (by omega) hS_card t
      rw [hEq, Finset.card_union_of_disjoint hDisjCS, hFc_card, hFs_card]
    refine ⟨{
      graph := G
      decAdj := inferInstance
      connected := hcycle_conn G hcyc
      contains_cycle := hcyc
      weight := fun u x => if G.Adj u x then (1 : ℝ) / 2 else 0
      weight_zero := fun u x h => by simp [h]
      weight_pos := fun u x h => by rw [if_pos h]; norm_num
      weight_symm := fun u x h => by rw [if_pos h, if_pos (G.symm.symm _ _ h)]; norm_num
      weight_sum := by
        intro u
        have hs : ∑ x : Fin v, (if G.Adj u x then (1 : ℝ) / 2 else 0) =
            ((Finset.univ.filter (fun x => G.Adj u x)).card : ℝ) / 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hs, hdeg_eq u, hba_real, hrem]
        by_cases hr : isRoot u
        · rw [if_pos hr, if_pos hr]; push_cast; ring
        · rw [if_neg hr, if_neg hr]; push_cast; ring
      deg_le := by
        intro u
        rw [hdeg_eq u]
        split_ifs <;> omega
      short_chord := by
        intro x y h
        have hv_q : 6 * (q + 2) < v := by
          rw [hDmax_def] at hv_gt
          have h1 : 6 * (q + 2) ≤ 2 * (3 * a * (q + 2)) := by
            calc 6 * (q + 2) = 6 * 1 * (q + 2) := by ring
              _ ≤ 6 * a * (q + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 ha)
              _ = 2 * (3 * a * (q + 2)) := by ring
          omega
        have hsg : (q + 1) * 2 ≤ v / 2 := by omega
        rcases h with ⟨d, hd, hca⟩ | hsl
        · simp only [Finset.mem_Icc] at hd
          have hcd := circAdj_cyclicDist (by omega) x y hca
          rw [hcd]
          calc d ≤ q := hd.2
            _ ≤ 3 * 1 * (q + 2) := by omega
            _ ≤ 3 * a * (q + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ha)
        · rcases hsl with ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · have hmb := sortedEmb_multi_step_bound S (by omega) hS_dense hsg t
            exact le_trans hmb.2 (by
              calc (q + 1) * 2 = 2 * 1 * (q + 1) := by ring
                _ ≤ 2 * a * (q + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ha)
                _ ≤ 3 * a * (q + 2) := by
                  exact Nat.mul_le_mul (Nat.mul_le_mul_right a (by omega)) (by omega))
          · rw [cyclicDist_symm]
            have hmb := sortedEmb_multi_step_bound S (by omega) hS_dense hsg t
            exact le_trans hmb.2 (by
              calc (q + 1) * 2 = 2 * 1 * (q + 1) := by ring
                _ ≤ 2 * a * (q + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ha)
                _ ≤ 3 * a * (q + 2) := by
                  exact Nat.mul_le_mul (Nat.mul_le_mul_right a (by omega)) (by omega))
      edge_cut_ge_three := fun T hT hTc =>
        sturmian_edge_cut_ge_three G (by
          have h1 : 6 ≤ Dmax := by
            rw [hDmax_def]
            calc 6 = 3 * 1 * 2 := by ring
              _ ≤ 3 * a * (q + 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 ha) (by omega)
          omega) S hS_dense (by omega) (by omega) hS_card hcyc
          (fun _ _ h => Or.inr h)
          (fun x y hsl => hdisj_layers x y hsl 1 (Finset.mem_Icc.mpr ⟨le_rfl, hq1⟩))
          T hT hTc
    }⟩
  · -- Case rrem > 0: a ≥ 2, integer-scaled Sturmian cycle weights w_i = (4 * m_i + 3) / (4 * a)
    have hrpos : 1 ≤ rrem := by omega
    have ha2 : 2 ≤ a := by omega
    -- m_val(u) = (a - 1 + (u.val % a) * rrem) % a
    let mVal : Fin v → ℕ := fun u => (a - 1 + (u.val % a) * rrem) % a
    let wAt : Fin v → ℝ := fun u => (4 * (mVal u : ℝ) + 3) / (4 * (a : ℝ))
    have hmVal_lt : ∀ u : Fin v, mVal u < a := fun u => Nat.mod_lt _ (by omega)
    have hwAt_bounds : ∀ u : Fin v, 0 < wAt u ∧ wAt u < 1 := by
      intro u
      have hm := hmVal_lt u
      have h1 : (0 : ℝ) < 4 * (mVal u : ℝ) + 3 := by positivity
      have h2 : 4 * (mVal u : ℝ) + 3 < 4 * (a : ℝ) := by
        have : mVal u + 1 ≤ a := hm
        have : (mVal u : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
        linarith
      have h4a : (0 : ℝ) < 4 * (a : ℝ) := by positivity
      exact ⟨div_pos h1 h4a, (div_lt_one h4a).mpr h2⟩
    have hmVal_step : ∀ u : Fin v,
        let u' : Fin v := ⟨(u.val + 1) % v, Nat.mod_lt _ hv_pos⟩
        mVal u' = (mVal u + rrem) % a := by
      intro u u'
      have ha_div_v : a ∣ v := dvd_mul_left a k
      have hu'_mod : u'.val % a = (u.val % a + 1) % a := by
        change ((u.val + 1) % v) % a = _
        rw [Nat.mod_mod_of_dvd _ ha_div_v, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < a by omega)]
      change (a - 1 + u'.val % a * rrem) % a = ((a - 1 + u.val % a * rrem) % a + rrem) % a
      rw [hu'_mod, Nat.add_mod ((a - 1 + u.val % a * rrem) % a), Nat.mod_mod, ← Nat.add_mod]
      have hmul : (u.val % a + 1) % a * rrem ≡ (u.val % a + 1) * rrem [MOD a] :=
        Nat.ModEq.mul_right rrem (Nat.mod_modEq _ _)
      have hadd := Nat.ModEq.add_left (a - 1) hmul
      change (a - 1 + (u.val % a + 1) % a * rrem) % a = (a - 1 + (u.val % a + 1) * rrem) % a at hadd
      rw [hadd]
      congr 1; ring
    let extra : Fin v → Prop := fun u => ¬isRoot u ∧ a ≤ mVal u + rrem
    have hdecExtra : DecidablePred extra := fun u => inferInstanceAs (Decidable (_ ∧ _))
    letI : DecidablePred extra := hdecExtra
    let S : Finset (Fin v) := Finset.univ.filter extra
    -- Weight balance equation at every vertex u
    have hw_balance : ∀ u : Fin v,
        let u' : Fin v := ⟨(u.val + 1) % v, Nat.mod_lt _ hv_pos⟩
        (if isRoot u then (1 : ℝ) else 0) + (1 - wAt u) + wAt u' +
          (q : ℝ) + (if extra u then (1 : ℝ) else 0) = (b : ℝ) / (a : ℝ) := by
      intro u u'
      have hstep := hmVal_step u
      have hm := hmVal_lt u
      have hmod_cases : mVal u' = mVal u + rrem ∨ mVal u' + a = mVal u + rrem := by
        rw [hstep]
        by_cases hlt : mVal u + rrem < a
        · left; exact Nat.mod_eq_of_lt hlt
        · right
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hba_real]
      by_cases hr : isRoot u
      · -- u is start of a root block, so u.val % a = 0, mVal u = a - 1, mVal u + rrem ≥ a
        rcases hr with ⟨blk, hmem, heq⟩
        have hmu : mVal u = a - 1 := by
          change (a - 1 + u.val % a * rrem) % a = a - 1
          rw [heq, Nat.mul_mod_left, zero_mul, add_zero, Nat.mod_eq_of_lt (by omega)]
        have hm' : mVal u' + a = mVal u + rrem := by
          have hm'_lt := hmVal_lt u'
          rcases hmod_cases with h1 | h2
          · omega
          · exact h2
        have hm'_r : (mVal u' : ℝ) - (mVal u : ℝ) = (rrem : ℝ) - (a : ℝ) := by
          have : (mVal u' : ℝ) + (a : ℝ) = (mVal u : ℝ) + (rrem : ℝ) := by exact_mod_cast hm'
          linarith
        have hex : ¬extra u := fun h => h.1 ⟨blk, hmem, heq⟩
        rw [if_pos ⟨blk, hmem, heq⟩, if_neg hex]
        simp only [wAt]
        field_simp [ha_pos.ne']
        linarith
      · by_cases hge : a ≤ mVal u + rrem
        · have hex : extra u := ⟨hr, hge⟩
          have hm' : mVal u' + a = mVal u + rrem := by
            rw [hstep]
            have hx : mVal u + rrem = (mVal u + rrem - a) + a := by omega
            rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm'_r : (mVal u' : ℝ) - (mVal u : ℝ) = (rrem : ℝ) - (a : ℝ) := by
            have : (mVal u' : ℝ) + (a : ℝ) = (mVal u : ℝ) + (rrem : ℝ) := by exact_mod_cast hm'
            linarith
          rw [if_neg hr, if_pos hex]
          simp only [wAt]
          field_simp [ha_pos.ne']
          linarith
        · have hex : ¬extra u := fun h => hge h.2
          have hm' : mVal u' = mVal u + rrem := by
            rw [hstep, Nat.mod_eq_of_lt (by omega)]
          have hm'_r : (mVal u' : ℝ) - (mVal u : ℝ) = (rrem : ℝ) := by
            have : (mVal u' : ℝ) = (mVal u : ℝ) + (rrem : ℝ) := by exact_mod_cast hm'
            linarith
          rw [if_neg hr, if_neg hex]
          simp only [wAt]
          field_simp [ha_pos.ne']
          linarith
    -- Every 0-root block contains at least one vertex in S
    have hblock_has_S : ∀ blk : Fin k, blk ∉ rootBlocks →
        ∃ i : ℕ, ∃ hi : i < a, (⟨blk.val * a + i, hlt_blk blk i hi⟩ : Fin v) ∈ S := by
      intro blk hnot
      have h0_lt : 0 < a := by omega
      have h0_mem : (⟨blk.val * a + 0, hlt_blk blk 0 h0_lt⟩ : Fin v) ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro hrt; exact hnot ((hroot_block_iff blk 0 h0_lt).mp hrt).2
        · change a ≤ (a - 1 + (blk.val * a + 0) % a * rrem) % a + rrem
          rw [add_zero, Nat.mul_mod_left, zero_mul, add_zero, Nat.mod_eq_of_lt (by omega)]
          omega
      exact ⟨0, h0_lt, h0_mem⟩
    -- Every interval of length 3*a contains an element of S
    have hS_dense : ∀ j : ℕ, j < v →
        ∃ d : ℕ, d < 3 * a ∧ (⟨(j + d) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) ∈ S := by
      intro j hj
      have hdiv_lt : j / a < k := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hv_def]; exact hj)
      let b0 : Fin k := ⟨j / a, hdiv_lt⟩
      let b1 : Fin k := ⟨(b0.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      let b2 : Fin k := ⟨(b0.val + 2) % k, Nat.mod_lt _ (by omega)⟩
      have hgood : b1 ∉ rootBlocks ∨ b2 ∉ rootBlocks := by
        by_contra hboth
        push Not at hboth
        exact hno_adj b1 hboth.1 b2 hboth.2 (by
          change (b0.val + 2) % k = ((b0.val + 1) % k + 1) % k
          rw [Nat.add_mod ((b0.val + 1) % k) 1 k, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
      have hj_lo : b0.val * a ≤ j := by
        simpa [mul_comm] using Nat.div_mul_le_self j a
      have hj_hi : j < b0.val * a + a := by
        have hdm := Nat.div_add_mod j a
        have hml := Nat.mod_lt j ha
        calc j = a * (j / a) + j % a := hdm.symm
          _ = b0.val * a + j % a := by change a * b0.val + _ = _; rw [mul_comm]
          _ < b0.val * a + a := Nat.add_lt_add_left hml _
      have hmk_witness : ∀ (blk : Fin k) (i : ℕ) (hi : i < a),
          (⟨blk.val * a + i, hlt_blk blk i hi⟩ : Fin v) ∈ S →
          ((blk.val * a + i + v - j) % v) < 3 * a →
          ∃ d : ℕ, d < 3 * a ∧ (⟨(j + d) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) ∈ S := by
        intro blk i hi hmem hd_lt
        refine ⟨(blk.val * a + i + v - j) % v, hd_lt, ?_⟩
        have hval_eq : (j + (blk.val * a + i + v - j) % v) % v = blk.val * a + i := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : j + (blk.val * a + i + v - j) = (blk.val * a + i) + v := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (hlt_blk blk i hi)]
        have hfin_eq : (⟨(j + (blk.val * a + i + v - j) % v) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) =
            ⟨blk.val * a + i, hlt_blk blk i hi⟩ := Fin.ext hval_eq
        rwa [hfin_eq]
      rcases hgood with hb1 | hb2
      · rcases hblock_has_S b1 hb1 with ⟨i, hi, hmem⟩
        apply hmk_witness b1 i hi hmem
        have hb0_lt := b0.isLt
        by_cases hwrap : b0.val + 1 < k
        · have hb1v : b1.val = b0.val + 1 := Nat.mod_eq_of_lt hwrap
          have hmul1 : b1.val * a = b0.val * a + a := by rw [hb1v]; ring
          have hlt_v := hlt_blk b1 i hi
          have hdeq : (b1.val * a + i + v - j) % v = b1.val * a + i - j := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [show b1.val * a + i + v - j - v = b1.val * a + i - j by omega]
          rw [hdeq]; omega
        · have hb1v : b1.val = 0 := by
            change (b0.val + 1) % k = 0
            rw [show b0.val + 1 = k by omega, Nat.mod_self]
          have hv_eq : v = b0.val * a + a := by
            have hk_eq : k = b0.val + 1 := by omega
            calc v = k * a := hv_def
              _ = (b0.val + 1) * a := congrArg (· * a) hk_eq
              _ = b0.val * a + a := by ring
          have hmul1 : b1.val * a = 0 := by rw [hb1v, zero_mul]
          have h1 : a ≤ b0.val * a := Nat.le_mul_of_pos_left a (by omega)
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rcases hblock_has_S b2 hb2 with ⟨i, hi, hmem⟩
        apply hmk_witness b2 i hi hmem
        have hb0_lt := b0.isLt
        by_cases hwrap : b0.val + 2 < k
        · have hb2v : b2.val = b0.val + 2 := Nat.mod_eq_of_lt hwrap
          have hmul2 : b2.val * a = b0.val * a + 2 * a := by rw [hb2v]; ring
          have hlt_v := hlt_blk b2 i hi
          have hdeq : (b2.val * a + i + v - j) % v = b2.val * a + i - j := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [show b2.val * a + i + v - j - v = b2.val * a + i - j by omega]
          rw [hdeq]; omega
        · have hb2v : b2.val = b0.val + 2 - k := by
            change (b0.val + 2) % k = b0.val + 2 - k
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsum_m : b2.val * a + v = b0.val * a + 2 * a := by
            rw [hb2v, hv_def, ← add_mul]
            have hk_le : k ≤ b0.val + 2 := Nat.le_of_not_lt hwrap
            have hadd : b0.val + 2 - k + k = b0.val + 2 := Nat.sub_add_cancel hk_le
            calc (b0.val + 2 - k + k) * a = (b0.val + 2) * a := congrArg (· * a) hadd
              _ = b0.val * a + 2 * a := by ring
          have hlt_k : b2.val < b0.val := by omega
          have hle_b : b2.val * a + a ≤ b0.val * a := by
            calc b2.val * a + a = (b2.val + 1) * a := by ring
              _ ≤ b0.val * a := Nat.mul_le_mul_right a hlt_k
          rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hS_card : 2 * (q + 2) < S.card := by
      let goodBlocks := Finset.univ.filter (fun blk : Fin k => blk ∉ rootBlocks)
      have hgb_card : 2 * goodBlocks.card > k := by
        have hsum : goodBlocks.card + rootBlocks.card = k := by
          have : goodBlocks = rootBlocksᶜ := by ext x; simp [goodBlocks]
          rw [this, Finset.card_compl, Fintype.card_fin]
          omega
        omega
      let f : Fin k → Fin v := fun blk =>
        if h : blk ∉ rootBlocks then
          let i := Classical.choose (hblock_has_S blk h)
          let hi := Classical.choose (Classical.choose_spec (hblock_has_S blk h))
          ⟨blk.val * a + i, hlt_blk blk i hi⟩
        else ⟨0, hv_pos⟩
      have hsub : goodBlocks.image f ⊆ S := by
        intro u hu
        simp only [Finset.mem_image, goodBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨blk, hnot, rfl⟩
        simp only [f, hnot, dite_true]
        exact Classical.choose_spec (Classical.choose_spec (hblock_has_S blk hnot))
      have hinj : Set.InjOn f goodBlocks := by
        intro b1 h1 b2 h2 heq
        simp only [goodBlocks, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hval : (f b1).val = (f b2).val := congrArg Fin.val heq
        simp only [f, h1, h2, dite_true] at hval
        set i1 := Classical.choose (hblock_has_S b1 h1)
        set i2 := Classical.choose (hblock_has_S b2 h2)
        have hi1 : i1 < a := Classical.choose (Classical.choose_spec (hblock_has_S b1 h1))
        have hi2 : i2 < a := Classical.choose (Classical.choose_spec (hblock_has_S b2 h2))
        have hdiv : (i1 + b1.val * a) / a = (i2 + b2.val * a) / a := by
          rw [add_comm i1, add_comm i2]
          exact congrArg (· / a) hval
        rw [Nat.add_mul_div_right i1 b1.val ha, Nat.add_mul_div_right i2 b2.val ha,
            Nat.div_eq_of_lt hi1, Nat.div_eq_of_lt hi2, zero_add, zero_add] at hdiv
        exact Fin.ext hdiv
      have hge : goodBlocks.card ≤ S.card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      omega
    have h2_le_S : 2 ≤ S.card := by
      have h1 : 2 ≤ 2 * (q + 2) := by
        calc 2 = 2 * 1 := by ring
          _ ≤ 2 * (q + 2) := Nat.mul_le_mul_left 2 (Nat.succ_pos _)
      exact le_trans h1 (le_of_lt hS_card)
    have hsg_le : (q + 2) * (3 * a) ≤ v / 2 := by
      have hv_ge : 2 * Dmax ≤ v := le_of_lt hv_gt
      have heq_d : (q + 2) * (3 * a) = Dmax := by rw [hDmax_def]; ring
      rw [heq_d]; omega
    have hq1_le_half : q + 1 ≤ v / 2 := by
      have h1 : q + 1 ≤ (q + 2) * (3 * a) := by
        calc q + 1 ≤ q + 2 := by omega
          _ = (q + 2) * 1 := by ring
          _ ≤ (q + 2) * (3 * a) := Nat.mul_le_mul_left _ (by omega)
      exact le_trans h1 hsg_le
    have hDmax_ge6 : 6 ≤ Dmax := by
      rw [hDmax_def]
      calc 6 = 3 * 1 * 2 := by ring
        _ ≤ 3 * a * (q + 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 ha) (Nat.le_add_left 2 q)
    have hv4 : 4 ≤ v := by omega
    have hv_gt_q1 : q + 1 < v :=
      lt_of_le_of_lt hq1_le_half (Nat.div_lt_self hv_pos (by norm_num))
    have hq2_lt_S : q + 2 < S.card := by omega
    let G : SimpleGraph (Fin v) := {
      Adj := fun x y => (∃ d ∈ Finset.Icc 1 (q + 1), circAdj v d x y) ∨
        subsetLayerAdj (sortedEmb S) (q + 2) x y
      symm := ⟨by
        intro x y h
        rcases h with ⟨d, hd, hca⟩ | hsl
        · exact Or.inl ⟨d, hd, circAdj_symm v d x y hca⟩
        · exact Or.inr (subsetLayerAdj_symm _ _ x y hsl)⟩
      loopless := ⟨by
        intro x h
        rcases h with ⟨d, hd, hca⟩ | hsl
        · simp only [Finset.mem_Icc] at hd
          exact circAdj_irrefl hd.1 (lt_of_le_of_lt hd.2 hv_gt_q1) x hca
        · exact subsetLayerAdj_irrefl _ (sortedEmb S).injective (Nat.succ_pos (q + 1)) hq2_lt_S x hsl⟩
    }
    letI : DecidableRel G.Adj := fun x y => inferInstanceAs (Decidable (_ ∨ _))
    have hcyc : ∀ x y : Fin v, circAdj v 1 x y → G.Adj x y := fun x y h =>
      Or.inl ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le q)⟩, h⟩
    have hdisj_layers : ∀ x y : Fin v,
        subsetLayerAdj (sortedEmb S) (q + 2) x y →
        ∀ d ∈ Finset.Icc 1 (q + 1), ¬circAdj v d x y := by
      intro x y hsl d hd hca
      simp only [Finset.mem_Icc] at hd
      have hcd := circAdj_cyclicDist (by exact le_trans hd.2 hq1_le_half) x y hca
      rcases hsl with ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hmb := sortedEmb_multi_step_bound S h2_le_S hS_dense hsg_le t
        have hlo : q + 2 ≤ cyclicDist v (sortedEmb S t) _ := hmb.1
        omega
      · have hmb := sortedEmb_multi_step_bound S h2_le_S hS_dense hsg_le t
        rw [cyclicDist_symm] at hcd
        have hlo : q + 2 ≤ cyclicDist v (sortedEmb S t) _ := hmb.1
        omega
    have hdisj_circ : ∀ (d1 d2 : ℕ), d1 ∈ Finset.Icc 1 (q + 1) → d2 ∈ Finset.Icc 1 (q + 1) →
        d1 ≠ d2 → ∀ x y : Fin v, ¬(circAdj v d1 x y ∧ circAdj v d2 x y) := by
      intro d1 d2 h1 h2 hne x y ⟨ha1, ha2⟩
      simp only [Finset.mem_Icc] at h1 h2
      have hc1 := circAdj_cyclicDist (by omega) x y ha1
      have hc2 := circAdj_cyclicDist (by omega) x y ha2
      omega
    have hdeg_eq : ∀ u : Fin v,
        (Finset.univ.filter (fun x => G.Adj u x)).card =
          2 * (q + 1) + if extra u then 2 else 0 := by
      intro u
      let Fc := (Finset.Icc 1 (q + 1)).biUnion (fun d => Finset.univ.filter (fun x => circAdj v d u x))
      let Fs := Finset.univ.filter (fun x => subsetLayerAdj (sortedEmb S) (q + 2) u x)
      have hEq : Finset.univ.filter (fun x => G.Adj u x) = Fc ∪ Fs := by
        ext x; simp [G, Fc, Fs]
      have hDisjCS : Disjoint Fc Fs := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Fc, Fs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        rcases hx1 with ⟨d, hd, hca⟩
        exact hdisj_layers u x hx2 d hd hca
      have hFc_card : Fc.card = 2 * (q + 1) := by
        rw [Finset.card_biUnion]
        · calc
            ∑ d ∈ Finset.Icc 1 (q + 1), (Finset.univ.filter (fun x => circAdj v d u x)).card
                = ∑ _d ∈ Finset.Icc 1 (q + 1), 2 := by
                  refine Finset.sum_congr rfl fun d hd => ?_
                  simp only [Finset.mem_Icc] at hd
                  have h2q1_lt : 2 * (q + 1) < v := by
                    calc 2 * (q + 1) ≤ 2 * (q + 2) := Nat.mul_le_mul_left 2 (by omega)
                      _ = 2 * (1 * (q + 2)) := by ring
                      _ ≤ 2 * (3 * a * (q + 2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
                      _ = 2 * Dmax := by rw [hDmax_def]
                      _ < v := hv_gt
                  exact circAdj_card_neighbors hd.1 (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hd.2) h2q1_lt) u
            _ = 2 * (q + 1) := by simp [Nat.card_Icc]; omega
        · intro d1 hd1 d2 hd2 hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          exact hdisj_circ d1 d2 hd1 hd2 hne u x ⟨hx1, hx2⟩
      have hFs_card : Fs.card = if extra u then 2 else 0 := by
        by_cases hx : extra u
        · simp only [hx, ite_true]
          have hmem : u ∈ S := by simp [S, hx]
          obtain ⟨t, ht⟩ := (sortedEmb_range S u).mpr hmem
          dsimp only [Fs]
          rw [← ht]
          exact subsetLayerAdj_card_neighbors_of_mem (sortedEmb S) (sortedEmb S).injective
            (by omega) hS_card t
        · simp only [hx, ite_false]
          exact subsetLayerAdj_card_neighbors_of_not_mem (sortedEmb S) (q + 2) u (fun t ht => by
            have hmem : u ∈ S := by rw [ht]; exact Finset.orderEmbOfFin_mem S rfl t
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact hx hmem)
      rw [hEq, Finset.card_union_of_disjoint hDisjCS, hFc_card, hFs_card]
    -- Define edge weights: cycle edge (u, u+1) gets (wAt u', 1 - wAt u'), chords get 1/2
    let w : Fin v → Fin v → ℝ := fun u x =>
      if x.val = (u.val + 1) % v then wAt x
      else if u.val = (x.val + 1) % v then 1 - wAt u
      else if G.Adj u x then (1 : ℝ) / 2
      else 0
    have hcyc_ne_both : ∀ u x : Fin v,
        ¬(x.val = (u.val + 1) % v ∧ u.val = (x.val + 1) % v) := by
      intro u x ⟨h1, h2⟩
      have hvu := u.isLt; have hvx := x.isLt
      by_cases h1lt : u.val + 1 < v <;> by_cases h2lt : x.val + 1 < v
      · rw [Nat.mod_eq_of_lt h1lt] at h1; rw [Nat.mod_eq_of_lt h2lt] at h2; omega
      · rw [Nat.mod_eq_of_lt h1lt] at h1
        rw [show x.val + 1 = v by omega, Nat.mod_self] at h2; omega
      · rw [show u.val + 1 = v by omega, Nat.mod_self] at h1
        rw [Nat.mod_eq_of_lt h2lt] at h2; omega
      · rw [show u.val + 1 = v by omega, Nat.mod_self] at h1
        rw [show x.val + 1 = v by omega, Nat.mod_self] at h2; omega
    refine ⟨{
      graph := G
      decAdj := inferInstance
      connected := hcycle_conn G hcyc
      contains_cycle := hcyc
      weight := w
      weight_zero := by
        intro u x hnot
        have h1 : x.val ≠ (u.val + 1) % v := fun h => hnot (hcyc u x (Or.inl h))
        have h2 : u.val ≠ (x.val + 1) % v := fun h => hnot (hcyc u x (Or.inr h))
        simp [w, h1, h2, hnot]
      weight_pos := by
        intro u x hadj
        simp only [w]
        split_ifs with h1 h2
        · exact (hwAt_bounds x).1
        · linarith [(hwAt_bounds u).2]
        · norm_num
      weight_symm := by
        intro u x hadj
        simp only [w]
        by_cases h1 : x.val = (u.val + 1) % v
        · have h2 : u.val ≠ (x.val + 1) % v := fun h => hcyc_ne_both u x ⟨h1, h⟩
          rw [if_pos h1, if_neg h2, if_pos h1]; ring
        · by_cases h2 : u.val = (x.val + 1) % v
          · rw [if_neg h1, if_pos h2, if_pos h2]; ring
          · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1,
                if_pos hadj, if_pos (G.symm.symm _ _ hadj)]; norm_num
      weight_sum := by
        intro u
        let u' : Fin v := ⟨(u.val + 1) % v, Nat.mod_lt _ hv_pos⟩
        let u_prev : Fin v := ⟨(u.val + v - 1) % v, Nat.mod_lt _ hv_pos⟩
        have huprev_step : u.val = (u_prev.val + 1) % v := by
          change u.val = ((u.val + v - 1) % v + 1) % v
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hx : u.val + v - 1 + 1 = u.val + v := by omega
          rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
        have hu_ne : u' ≠ u_prev := by
          intro h
          have : u'.val = u_prev.val := congrArg Fin.val h
          exact hcyc_ne_both u u' ⟨rfl, by rw [this]; exact huprev_step⟩
        have hdiff : ∀ x : Fin v,
            w u x = (if G.Adj u x then (1 : ℝ) / 2 else 0) +
              (if x = u' then wAt u' - 1/2 else 0) +
              (if x = u_prev then (1 - wAt u) - 1/2 else 0) := by
          intro x
          by_cases hx1 : x = u'
          · subst hx1
            have h1 : u'.val = (u.val + 1) % v := rfl
            have hadj : G.Adj u u' := hcyc u u' (Or.inl h1)
            change (if u'.val = (u.val + 1) % v then wAt u' else _) = _
            rw [if_pos h1, if_pos hadj, if_pos rfl, if_neg hu_ne]; ring
          · by_cases hx2 : x = u_prev
            · subst hx2
              have h1 : u_prev.val ≠ (u.val + 1) % v := fun h => hx1 (Fin.ext h)
              have hadj : G.Adj u u_prev := hcyc u u_prev (Or.inr huprev_step)
              change (if u_prev.val = (u.val + 1) % v then wAt u_prev else
                if u.val = (u_prev.val + 1) % v then 1 - wAt u else _) = _
              rw [if_neg h1, if_pos huprev_step, if_pos hadj, if_neg hx1, if_pos rfl]; ring
            · have h1 : x.val ≠ (u.val + 1) % v := fun h => hx1 (Fin.ext h)
              have h2 : u.val ≠ (x.val + 1) % v := fun h => hx2 (by
                apply Fin.ext
                change x.val = (u.val + v - 1) % v
                have hx := x.isLt
                by_cases hlt : x.val + 1 < v
                · rw [Nat.mod_eq_of_lt hlt] at h
                  have hy : u.val + v - 1 = x.val + v := by omega
                  rw [hy, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
                · rw [show x.val + 1 = v by omega, Nat.mod_self] at h
                  have hy : u.val + v - 1 = x.val := by omega
                  rw [hy, Nat.mod_eq_of_lt hx])
              change (if x.val = (u.val + 1) % v then _ else
                if u.val = (x.val + 1) % v then _ else if G.Adj u x then (1 : ℝ) / 2 else 0) = _
              rw [if_neg h1, if_neg h2, if_neg hx1, if_neg hx2]; ring
        have hsum_w : ∑ x : Fin v, w u x =
            ((Finset.univ.filter (fun x => G.Adj u x)).card : ℝ) / 2 +
              (wAt u' - 1/2) + ((1 - wAt u) - 1/2) := by
          simp_rw [hdiff]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          congr 2
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hsum_w, hdeg_eq u]
        have hbal := hw_balance u
        have hu'_eq : u' = ⟨(u.val + 1) % v, Nat.mod_lt _ hv_pos⟩ := rfl
        rw [hu'_eq]
        have hdeg_r : ((2 * (q + 1) + if extra u then 2 else 0 : ℕ) : ℝ) / 2 =
            (q : ℝ) + 1 + if extra u then (1 : ℝ) else 0 := by
          by_cases hx : extra u <;> simp only [hx, ite_true, ite_false] <;> push_cast <;> ring
        rw [hdeg_r]
        have hroot_eq : ∀ (d1 d2 : Decidable (∃ blk ∈ rootBlocks, u.val = blk.val * a)),
            @ite ℝ (∃ blk ∈ rootBlocks, u.val = blk.val * a) d1 1 0 =
            @ite ℝ (∃ blk ∈ rootBlocks, u.val = blk.val * a) d2 1 0 := fun _ _ => by congr 1
        refine Eq.trans (congrArg (· + _) (hroot_eq _ (hdecRoot u))) ?_
        have hbal' : (if isRoot u then (1 : ℝ) else 0) + (1 - wAt u) +
            wAt ⟨(u.val + 1) % v, Nat.mod_lt _ hv_pos⟩ + (q : ℝ) +
            (if extra u then (1 : ℝ) else 0) = (b : ℝ) / (a : ℝ) := hbal
        exact Eq.trans (by ring) hbal'
      deg_le := by
        intro u
        rw [hdeg_eq u]
        split_ifs <;> omega
      short_chord := by
        intro x y h
        rcases h with ⟨d, hd, hca⟩ | hsl
        · simp only [Finset.mem_Icc] at hd
          have hcd := circAdj_cyclicDist (le_trans hd.2 hq1_le_half) x y hca
          rw [hcd]
          calc d ≤ q + 1 := hd.2
            _ ≤ q + 2 := by omega
            _ = 1 * (q + 2) := by ring
            _ ≤ (3 * a) * (q + 2) := Nat.mul_le_mul_right _ (by omega)
        · rcases hsl with ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · have hmb := sortedEmb_multi_step_bound S h2_le_S hS_dense hsg_le t
            have hle_d : (q + 2) * (3 * a) ≤ 3 * a * (q + 2) := by ring_nf; exact le_rfl
            exact le_trans hmb.2 hle_d
          · rw [cyclicDist_symm]
            have hmb := sortedEmb_multi_step_bound S h2_le_S hS_dense hsg_le t
            have hle_d : (q + 2) * (3 * a) ≤ 3 * a * (q + 2) := by ring_nf; exact le_rfl
            exact le_trans hmb.2 hle_d
      edge_cut_ge_three := fun T hT hTc =>
        sturmian_edge_cut_ge_three G hv4 S hS_dense (by omega) (Nat.succ_pos (q + 1)) hS_card hcyc
          (fun _ _ h => Or.inr h)
          (fun x y hsl => hdisj_layers x y hsl 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le q)⟩))
          T hT hTc
    }⟩

/-- Specification of the 1-rooted strictly balanced graph H1. -/
private structure GraphH1 (a b : ℕ) where
  v : ℕ
  hv_pos : 0 < v
  rooted : RootedGraph 1 v
  special : Fin v
  root_adj_special : rooted.graph.Adj (.inl 0) (.inr special)
  balanced_eq : b * v = a * rooted.edgeCount
  strict_balance : ∀ T : Finset (Fin v), T.Nonempty → T ≠ Finset.univ →
    (T.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (rooted.subEdgeCount T : ℝ) ≥ 1 / (b : ℝ)
  two_connected : ∀ x : Fin 1 ⊕ Fin v,
    (rooted.graph.induce {z | z ≠ x}).Connected
  root_unique_max_deg : ∀ u : Fin v,
    (Finset.univ.filter (fun z => rooted.graph.Adj (.inr u) z)).card <
    (Finset.univ.filter (fun z => rooted.graph.Adj (.inl 0) z)).card
  special_fixed : ∀ φ : rooted.graph ≃g rooted.graph,
    φ (.inl 0) = .inl 0 → φ (.inr special) = .inr special

/-- Specification of the 2-rooted strictly balanced graph H0. -/
private structure GraphH0 (a b v1 : ℕ) where
  v : ℕ
  hv_pos : 0 < v
  rooted : RootedGraph 2 v
  r1_nbr : Fin v
  r2_nbr : Fin v
  r1_adj : rooted.graph.Adj (.inl 0) (.inr r1_nbr)
  r2_adj : rooted.graph.Adj (.inl 1) (.inr r2_nbr)
  r1_unique_nbr : ∀ z, rooted.graph.Adj (.inl 0) z → z = .inr r1_nbr
  r2_unique_nbr : ∀ z, rooted.graph.Adj (.inl 1) z → z = .inr r2_nbr
  balanced_eq : b * v = a * rooted.edgeCount
  strict_balance : ∀ T : Finset (Fin v), T.Nonempty → T ≠ Finset.univ →
    (T.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (rooted.subEdgeCount T : ℝ) ≥ 1 / (b : ℝ)
  interior_conn : rooted.interiorGraph.Connected
  interior_contains_cycle : ∀ x y : Fin v, circAdj v 1 x y → rooted.interiorGraph.Adj x y
  interior_edge_cut : ∀ T : Finset (Fin v), 3 * a < T.card → 3 * a < Tᶜ.card →
    3 ≤ (Finset.univ.filter fun p : Fin v × Fin v =>
      p.1 ∈ T ∧ p.2 ∈ Tᶜ ∧ rooted.interiorGraph.Adj p.1 p.2).card
  dist_gt : ∀ p : rooted.graph.Walk (.inl 0) (.inl 1), v1 + 3 * a + 20 < p.length
  v_gt : v1 + 20 < v

/-- Existence of GraphH1 for every 1 ≤ a < b. -/
private lemma exists_graphH1 {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    Nonempty (GraphH1 a b) := by
  set q := (b - a) / a
  set Cmax := 2 * q + 4
  set Dmax := 3 * a * (q + 2)
  set Dr := Cmax + 4
  set k := 100 * Dmax * Dr + 100
  set v := k * a
  have hDr_def : Dr = Cmax + 4 := rfl
  have hDmax_def : Dmax = 3 * a * (q + 2) := rfl
  have hk_def : k = 100 * Dmax * Dr + 100 := rfl
  have hv_def : v = k * a := rfl
  have hDmax_pos : 1 ≤ Dmax := by
    rw [hDmax_def]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) ha) (Nat.succ_pos _)
  have hDr_ge : 4 ≤ Dr := by omega
  have hDr_lt_half : 2 * Dr < k / 2 := by
    have hk_two : k = 2 * (50 * Dmax * Dr + 50) := by rw [hk_def]; ring
    have hk_half : k / 2 = 50 * Dmax * Dr + 50 := by omega
    rw [hk_half]
    have h0 : Dr ≤ Dmax * Dr := Nat.le_mul_of_pos_left Dr hDmax_pos
    have h1 : 50 * Dr ≤ 50 * Dmax * Dr := by
      calc 50 * Dr = 50 * Dr := rfl
        _ ≤ 50 * (Dmax * Dr) := Nat.mul_le_mul_left 50 h0
        _ = 50 * Dmax * Dr := by ring
    omega
  -- Root blocks: 2*m for m ∈ [0, Dr - 2], plus k / 2
  let nearBlocks : Finset (Fin k) :=
    (Finset.univ : Finset (Fin (Dr - 1))).image (fun m => ⟨2 * m.val, by have := m.isLt; omega⟩)
  let farBlk : Fin k := ⟨k / 2, by omega⟩
  let rootBlocks : Finset (Fin k) := insert farBlk nearBlocks
  have hfar_not_near : farBlk ∉ nearBlocks := by
    simp only [nearBlocks, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, farBlk]
    rintro ⟨m, heq⟩
    have hm := m.isLt
    omega
  have hroot_card : rootBlocks.card = Dr := by
    rw [Finset.card_insert_of_notMem hfar_not_near, Finset.card_image_of_injective]
    · simp; omega
    · intro m1 m2 h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
  have hno_adj : ∀ b1 ∈ rootBlocks, ∀ b2 ∈ rootBlocks, b2.val ≠ (b1.val + 1) % k := by
    intro b1 h1 b2 h2 heq
    have hval1 : b1.val = k / 2 ∨ (∃ m < Dr - 1, b1.val = 2 * m) := by
      simp only [rootBlocks, Finset.mem_insert, nearBlocks, Finset.mem_image,
        Finset.mem_univ, true_and, Fin.ext_iff, farBlk] at h1
      rcases h1 with h | ⟨m, h⟩
      · left; exact h
      · right; exact ⟨m.val, m.isLt, h.symm⟩
    have hval2 : b2.val = k / 2 ∨ (∃ m < Dr - 1, b2.val = 2 * m) := by
      simp only [rootBlocks, Finset.mem_insert, nearBlocks, Finset.mem_image,
        Finset.mem_univ, true_and, Fin.ext_iff, farBlk] at h2
      rcases h2 with h | ⟨m, h⟩
      · left; exact h
      · right; exact ⟨m.val, m.isLt, h.symm⟩
    have h1lt : b1.val + 1 < k := by
      rcases hval1 with h | ⟨m, hm, h⟩ <;> omega
    rw [Nat.mod_eq_of_lt h1lt] at heq
    rcases hval1 with h1' | ⟨m1, hm1, h1'⟩ <;> rcases hval2 with h2' | ⟨m2, hm2, h2'⟩ <;> omega
  have hk_large : k ≥ 12 * (q + 2) + 12 := by
    rw [hk_def, hDmax_def]
    have h1 : 3 * (q + 2) ≤ 3 * a * (q + 2) := by
      calc 3 * (q + 2) = 3 * 1 * (q + 2) := by ring
        _ ≤ 3 * a * (q + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ha)
    have h2 : 3 * a * (q + 2) * 4 ≤ 3 * a * (q + 2) * Dr := Nat.mul_le_mul_left _ hDr_ge
    have h3 : 100 * (3 * a * (q + 2)) * Dr = 100 * (3 * a * (q + 2) * Dr) := by ring
    omega
  obtain ⟨S⟩ := exists_sturmianInterior ha hab rootBlocks hk_large hno_adj (by omega)
  have hv_pos : 0 < v := by rw [hv_def]; exact Nat.mul_pos (by omega) ha
  let G : SimpleGraph (Fin 1 ⊕ Fin v) := {
    Adj := fun x y => match x, y with
      | .inl _, .inl _ => False
      | .inl _, .inr u => ∃ blk ∈ rootBlocks, u.val = blk.val * a
      | .inr u, .inl _ => ∃ blk ∈ rootBlocks, u.val = blk.val * a
      | .inr u, .inr w => S.graph.Adj u w
    symm := ⟨by
      intro x y h
      cases x <;> cases y
      · exact h
      · exact h
      · exact h
      · exact S.graph.symm.symm _ _ h⟩
    loopless := ⟨by
      intro x h
      cases x with
      | inl _ => exact h
      | inr u => exact S.graph.loopless.irrefl u h⟩
  }
  letI : DecidableRel G.Adj := fun x y =>
    match x, y with
    | .inl _, .inl _ => isFalse id
    | .inl _, .inr u => inferInstanceAs (Decidable (∃ blk ∈ rootBlocks, u.val = blk.val * a))
    | .inr u, .inl _ => inferInstanceAs (Decidable (∃ blk ∈ rootBlocks, u.val = blk.val * a))
    | .inr u, .inr w => S.decAdj u w
  let H : RootedGraph 1 v := {
    graph := G
    decAdj := inferInstance
    no_root_edge := fun _ _ h => h
  }
  have hrootDeg_eq : ∀ u : Fin v,
      (H.rootDeg u : ℝ) = if ∃ blk ∈ rootBlocks, u.val = blk.val * a then 1 else 0 := by
    intro u
    unfold RootedGraph.rootDeg
    by_cases hr : ∃ blk ∈ rootBlocks, u.val = blk.val * a
    · simp only [hr, ite_true]
      have : (Finset.univ.filter fun i : Fin 1 => H.graph.Adj (.inl i) (.inr u)) = Finset.univ := by
        ext i; simp [H, G, hr]
      rw [this]; simp
    · simp only [hr, ite_false]
      have : (Finset.univ.filter fun i : Fin 1 => H.graph.Adj (.inl i) (.inr u)) = ∅ := by
        ext i; simp [H, G, hr]
      rw [this]; simp
  have hbal := H.strictly_balanced_of_weights (b := b) ha (by omega)
    (by
      have hconn : S.graph.Connected := S.connected
      exact hconn)
    S.weight S.weight_zero S.weight_pos S.weight_symm (fun u => by
      rw [hrootDeg_eq u]; exact S.weight_sum u)
  let special : Fin v := ⟨farBlk.val * a, by rw [hv_def]; exact Nat.mul_lt_mul_of_pos_right farBlk.isLt ha⟩
  have hroot_nbr_card : (Finset.univ.filter (fun z => H.graph.Adj (.inl 0) z)).card = Dr := by
    have hbij : Finset.univ.filter (fun z => H.graph.Adj (.inl 0) z) =
        rootBlocks.image (fun blk : Fin k => (Sum.inr ⟨blk.val * a, by have := blk.isLt; nlinarith⟩ : Fin 1 ⊕ Fin v)) := by
      ext z
      cases z with
      | inl i => simp [H, G]
      | inr u =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, H, G,
          Sum.inr.injEq, Fin.ext_iff]
        constructor
        · rintro ⟨blk, hmem, heq⟩; exact ⟨blk, hmem, heq.symm⟩
        · rintro ⟨blk, hmem, heq⟩; exact ⟨blk, hmem, heq.symm⟩
    rw [hbij, Finset.card_image_of_injective]
    · exact hroot_card
    · intro b1 b2 h
      have hv1 : b1.val * a = b2.val * a := congrArg Fin.val (Sum.inr.inj h)
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right ha hv1)
  have hroot_unique : ∀ u : Fin v,
      (Finset.univ.filter (fun z => H.graph.Adj (.inr u) z)).card <
      (Finset.univ.filter (fun z => H.graph.Adj (.inl 0) z)).card := by
    intro u
    rw [hroot_nbr_card]
    let Fr := (Finset.univ : Finset (Fin 1)).image (Sum.inl : Fin 1 → Fin 1 ⊕ Fin v)
    let Fi := (Finset.univ.filter (fun x : Fin v => S.graph.Adj u x)).image (Sum.inr : Fin v → Fin 1 ⊕ Fin v)
    have hsub : Finset.univ.filter (fun z => H.graph.Adj (.inr u) z) ⊆ Fr ∪ Fi := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      cases z with
      | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      | inr x =>
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hz⟩))
    have hle1 : (Finset.univ.filter (fun z => H.graph.Adj (.inr u) z)).card ≤ Fr.card + Fi.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hFr : Fr.card = 1 := by simp [Fr]
    have hFi : Fi.card ≤ Cmax := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      exact S.deg_le u
    omega
  -- 2-connectivity: deleting any single vertex leaves a connected graph
  have h2conn : ∀ x : Fin 1 ⊕ Fin v, (H.graph.induce {z | z ≠ x}).Connected := by
    intro x
    cases x with
    | inl i =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      haveI : Nonempty {z : Fin 1 ⊕ Fin v | z ≠ Sum.inl 0} :=
        ⟨⟨.inr ⟨0, hv_pos⟩, by simp⟩⟩
      refine ⟨fun ⟨a1, ha1⟩ ⟨a2, ha2⟩ => ?_⟩
      cases a1 with
      | inl j => exact (ha1 (congrArg Sum.inl (Subsingleton.elim j 0))).elim
      | inr u1 =>
        cases a2 with
        | inl j => exact (ha2 (congrArg Sum.inl (Subsingleton.elim j 0))).elim
        | inr u2 =>
          obtain ⟨p⟩ := S.connected u1 u2
          have hlift : ∀ {s t : Fin v} (w : S.graph.Walk s t),
              (H.graph.induce {z | z ≠ Sum.inl 0}).Reachable
                ⟨.inr s, by simp⟩ ⟨.inr t, by simp⟩ := by
            intro s t w
            induction w with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons s1 s2 t1 hadj w' ih =>
              exact (SimpleGraph.Adj.reachable
                (G := H.graph.induce {z | z ≠ Sum.inl 0})
                (show (H.graph.induce {z | z ≠ Sum.inl 0}).Adj ⟨.inr s1, by simp⟩ ⟨.inr s2, by simp⟩ from hadj)).trans ih
          exact hlift p
    | inr u0 =>
      have hv_pos : 0 < v := by rw [hv_def]; exact Nat.mul_pos (by omega) ha
      have hv2 : 2 ≤ v := by
        rw [hv_def]
        exact le_trans (show 2 ≤ k by rw [hk_def]; omega) (Nat.le_mul_of_pos_right k ha)
      have hcyc_reach : ∀ (m : ℕ) (hm : m < v - 1),
          (H.graph.induce {z | z ≠ Sum.inr u0}).Reachable
            ⟨.inr ⟨(u0.val + 1) % v, Nat.mod_lt _ hv_pos⟩, by
              intro h; have hv1 : (u0.val + 1) % v = u0.val := congrArg Fin.val (Sum.inr.inj h)
              have hlt := u0.isLt
              by_cases h1 : u0.val + 1 < v
              · rw [Nat.mod_eq_of_lt h1] at hv1; omega
              · rw [show u0.val + 1 = v by omega, Nat.mod_self] at hv1; omega⟩
            ⟨.inr ⟨(u0.val + 1 + m) % v, Nat.mod_lt _ hv_pos⟩, by
              intro h; have hv1 : (u0.val + 1 + m) % v = u0.val := congrArg Fin.val (Sum.inr.inj h)
              have hlt := u0.isLt
              by_cases h1 : u0.val + 1 + m < v
              · rw [Nat.mod_eq_of_lt h1] at hv1; omega
              · have hsub_lt : u0.val + 1 + m - v < v := by omega
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt] at hv1; omega⟩ := by
        intro m
        induction m with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          intro hm
          refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
          change S.graph.Adj ⟨(u0.val + 1 + m) % v, _⟩ ⟨(u0.val + 1 + (m + 1)) % v, _⟩
          apply S.contains_cycle
          left
          change (u0.val + 1 + (m + 1)) % v = ((u0.val + 1 + m) % v + 1) % v
          rw [Nat.add_mod ((u0.val + 1 + m) % v), Nat.mod_mod, ← Nat.add_mod]
          exact congrArg (· % v) (by omega)
      have hreach_int : ∀ u : Fin v, (hu : u ≠ u0) →
          (H.graph.induce {z | z ≠ Sum.inr u0}).Reachable
            ⟨.inr ⟨(u0.val + 1) % v, Nat.mod_lt _ hv_pos⟩, by
              intro h; have hv1 : (u0.val + 1) % v = u0.val := congrArg Fin.val (Sum.inr.inj h)
              have hlt := u0.isLt
              by_cases h1 : u0.val + 1 < v
              · rw [Nat.mod_eq_of_lt h1] at hv1; omega
              · rw [show u0.val + 1 = v by omega, Nat.mod_self] at hv1; omega⟩
            ⟨.inr u, fun h => hu (Sum.inr.inj h)⟩ := by
        intro u hu
        have hlt_u := u.isLt; have hlt_0 := u0.isLt
        let m := (u.val + v - u0.val - 1) % v
        have hm_lt : m < v - 1 := by
          have hne_v : u.val ≠ u0.val := fun h => hu (Fin.ext h)
          by_cases hgt : u.val > u0.val
          · change (u.val + v - u0.val - 1) % v < v - 1
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · change (u.val + v - u0.val - 1) % v < v - 1
            rw [Nat.mod_eq_of_lt (by omega)]; omega
        have heq_u : (u0.val + 1 + m) % v = u.val := by
          change (u0.val + 1 + (u.val + v - u0.val - 1) % v) % v = u.val
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hx : u0.val + 1 + (u.val + v - u0.val - 1) = u.val + v := by omega
          rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_u]
        have hr := hcyc_reach m hm_lt
        convert hr using 1
        exact Subtype.ext (congrArg Sum.inr (Fin.ext heq_u.symm))
      -- Find a root neighbor distinct from u0
      have hex_rnbr : ∃ blk ∈ rootBlocks, (⟨blk.val * a, by have := blk.isLt; nlinarith⟩ : Fin v) ≠ u0 := by
        by_contra hall
        push_neg at hall
        have : rootBlocks.card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro b1 h1 b2 h2
          have hv1 := congrArg Fin.val (hall b1 h1)
          have hv2 := congrArg Fin.val (hall b2 h2)
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right ha (hv1.trans hv2.symm))
        omega
      rcases hex_rnbr with ⟨blk0, hblk0, hne0⟩
      let r0 : Fin v := ⟨blk0.val * a, by have := blk0.isLt; nlinarith⟩
      have hreach_root : (H.graph.induce {z | z ≠ Sum.inr u0}).Reachable
          ⟨.inr ⟨(u0.val + 1) % v, Nat.mod_lt _ hv_pos⟩, by
            intro h; have hv1 : (u0.val + 1) % v = u0.val := congrArg Fin.val (Sum.inr.inj h)
            have hlt := u0.isLt; have hv2 : 2 ≤ v := by nlinarith
            by_cases h1 : u0.val + 1 < v
            · rw [Nat.mod_eq_of_lt h1] at hv1; omega
            · rw [show u0.val + 1 = v by omega, Nat.mod_self] at hv1; omega⟩
          ⟨.inl 0, by simp⟩ :=
        (hreach_int r0 hne0).trans (SimpleGraph.Adj.reachable
          (show H.graph.Adj (.inr r0) (.inl 0) from ⟨blk0, hblk0, rfl⟩))
      haveI : Nonempty {z : Fin 1 ⊕ Fin v | z ≠ Sum.inr u0} :=
        ⟨⟨.inl 0, by simp⟩⟩
      refine ⟨fun ⟨a1, ha1⟩ ⟨a2, ha2⟩ => ?_⟩
      have hto : ∀ (a : Fin 1 ⊕ Fin v) (ha : a ≠ .inr u0),
          (H.graph.induce {z | z ≠ Sum.inr u0}).Reachable
            ⟨.inr ⟨(u0.val + 1) % v, Nat.mod_lt _ hv_pos⟩, by
              intro h; have hv1 : (u0.val + 1) % v = u0.val := congrArg Fin.val (Sum.inr.inj h)
              have hlt := u0.isLt; have hv2 : 2 ≤ v := by nlinarith
              by_cases h1 : u0.val + 1 < v
              · rw [Nat.mod_eq_of_lt h1] at hv1; omega
              · rw [show u0.val + 1 = v by omega, Nat.mod_self] at hv1; omega⟩ ⟨a, ha⟩ := by
        intro a ha'
        cases a with
        | inl i =>
          have : i = 0 := Subsingleton.elim i 0
          subst this; exact hreach_root
        | inr u =>
          exact hreach_int u (fun h => ha' (congrArg Sum.inr h))
      exact (hto a1 ha1).symm.trans (hto a2 ha2)
  -- Special vertex rigidity: in S.graph, special has distance ≥ v/(3*Dmax) from all other root neighbors,
  -- whereas every other root neighbor has distance ≤ 2*Dr*a to all other near root neighbors.
  have hspecial_fixed : ∀ φ : H.graph ≃g H.graph,
      φ (.inl 0) = .inl 0 → φ (.inr special) = .inr special := by
    intro φ hfix0
    have hmap_inr : ∀ u : Fin v, ∃ u' : Fin v, φ (.inr u) = .inr u' := by
      intro u
      cases h : φ (.inr u) with
      | inl i =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have : (Sum.inr u : Fin 1 ⊕ Fin v) = Sum.inl 0 := φ.injective (h.trans hfix0.symm)
        cases this
      | inr u' => exact ⟨u', rfl⟩
    let ψ : Fin v → Fin v := fun u => Classical.choose (hmap_inr u)
    have hψ_spec : ∀ u : Fin v, φ (.inr u) = .inr (ψ u) :=
      fun u => Classical.choose_spec (hmap_inr u)
    have hψ_adj : ∀ u w : Fin v, S.graph.Adj u w → S.graph.Adj (ψ u) (ψ w) := by
      intro u w h
      have := φ.map_rel_iff.mpr (show H.graph.Adj (.inr u) (.inr w) from h)
      rw [hψ_spec u, hψ_spec w] at this
      exact this
    -- Distance in S.graph between any two vertices u, w is at most cyclicDist v u w
    have hdist_le_cyclic : ∀ u w : Fin v, ∃ p : S.graph.Walk u w, p.length ≤ cyclicDist v u w := by
      intro u w
      have hdir : ∀ x y : Fin v, ∀ d : ℕ, y.val = (x.val + d) % v →
          ∃ p : S.graph.Walk x y, p.length ≤ d := by
        intro x y d
        induction d generalizing x with
        | zero =>
          intro h
          have : x = y := Fin.ext (by rw [h, add_zero, Nat.mod_eq_of_lt x.isLt])
          subst this
          exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
        | succ d ih =>
          intro h
          let x1 : Fin v := ⟨(x.val + 1) % v, Nat.mod_lt _ hv_pos⟩
          have hadj : S.graph.Adj x x1 := S.contains_cycle x x1 (Or.inl rfl)
          have hy : y.val = (x1.val + d) % v := by
            rw [h]; change (x.val + (d + 1)) % v = ((x.val + 1) % v + d) % v
            rw [Nat.add_mod ((x.val + 1) % v) d, Nat.mod_mod (x.val + 1), ← Nat.add_mod]
            exact congrArg (· % v) (by omega)
          rcases ih x1 hy with ⟨p, hp⟩
          exact ⟨SimpleGraph.Walk.cons hadj p, by simp; omega⟩
      unfold cyclicDist
      by_cases hle : (u.val + v - w.val) % v ≤ (w.val + v - u.val) % v
      · rw [min_eq_left hle]
        have heq : u.val = (w.val + (u.val + v - w.val) % v) % v := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hx : w.val + (u.val + v - w.val) = u.val + v := by have := u.isLt; have := w.isLt; omega
          rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
        rcases hdir w u _ heq with ⟨p, hp⟩
        exact ⟨p.reverse, by simpa using hp⟩
      · rw [min_eq_right (le_of_not_ge hle)]
        have heq : w.val = (u.val + (w.val + v - u.val) % v) % v := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hx : u.val + (w.val + v - u.val) = w.val + v := by have := u.isLt; have := w.isLt; omega
          rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
        exact hdir u w _ heq
    -- Show ψ(special) = special: assume ψ(special) = near vertex 2*m*a
    have hspec_nbr : H.graph.Adj (.inl 0) (.inr (ψ special)) := by
      rw [← hψ_spec special, ← hfix0]
      exact φ.map_rel_iff.mpr ⟨farBlk, Finset.mem_insert_self _ _, rfl⟩
    rcases hspec_nbr with ⟨blk_sp, hblk_sp, heq_sp⟩
    have hsp_eq : blk_sp = farBlk := by
      by_contra hne
      have hnear_sp : blk_sp ∈ nearBlocks := by
        simp only [rootBlocks, Finset.mem_insert] at hblk_sp
        exact hblk_sp.resolve_left hne
      simp only [nearBlocks, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff] at hnear_sp
      rcases hnear_sp with ⟨m0f, hm0_eq⟩
      let m0 : ℕ := m0f.val
      have hm0 : m0 < Dr - 1 := m0f.isLt
      -- Pick another near vertex (m1 ≠ m0)
      let m1 : ℕ := if m0 = 0 then 1 else 0
      have hm1_lt : m1 < Dr - 1 := by dsimp [m1]; split_ifs <;> omega
      have hm1_ne : m1 ≠ m0 := by dsimp [m1]; split_ifs <;> omega
      let b1 : Fin k := ⟨2 * m1, by omega⟩
      have hb1_mem : b1 ∈ rootBlocks :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨m1, hm1_lt⟩, Finset.mem_univ _, rfl⟩)
      let u1 : Fin v := ⟨b1.val * a, by rw [hv_def]; exact Nat.mul_lt_mul_of_pos_right b1.isLt ha⟩
      -- Pull back u1 under φ⁻¹
      have hinv_inl : φ.symm (.inl 0) = .inl 0 := by
        apply φ.injective; simp [hfix0]
      have hinv_inr : ∃ w : Fin v, φ.symm (.inr u1) = .inr w := by
        cases h : φ.symm (.inr u1) with
        | inl i =>
          have : i = 0 := Subsingleton.elim i 0
          subst this
          have : (Sum.inr u1 : Fin 1 ⊕ Fin v) = Sum.inl 0 := φ.symm.injective (h.trans hinv_inl.symm)
          cases this
        | inr w => exact ⟨w, rfl⟩
      rcases hinv_inr with ⟨w1, hw1⟩
      have hψw1 : ψ w1 = u1 := by
        have : φ (.inr w1) = .inr u1 := by rw [← hw1, φ.apply_symm_apply]
        exact Sum.inr.inj ((hψ_spec w1).symm.trans this)
      have hw1_nbr : H.graph.Adj (.inl 0) (.inr w1) := by
        rw [← hinv_inl, ← hw1]
        exact φ.symm.map_rel_iff.mpr ⟨b1, hb1_mem, rfl⟩
      have hw1_ne : w1 ≠ special := by
        intro h; subst h
        have : ψ special = u1 := hψw1
        have hval := congrArg Fin.val this
        have hdiv : blk_sp.val = b1.val := Nat.eq_of_mul_eq_mul_right ha (heq_sp.symm.trans hval)
        dsimp [b1] at hdiv
        rw [← hm0_eq] at hdiv
        omega
      rcases hw1_nbr with ⟨bw1, hbw1, heq_w1⟩
      have hbw1_near : bw1 ∈ nearBlocks := by
        simp only [rootBlocks, Finset.mem_insert] at hbw1
        rcases hbw1 with rfl | hn
        · exact (hw1_ne (Fin.ext heq_w1)).elim
        · exact hn
      simp only [nearBlocks, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff] at hbw1_near
      rcases hbw1_near with ⟨mw1f, hmw1_eq⟩
      let mw1 : ℕ := mw1f.val
      have hmw1 : mw1 < Dr - 1 := mw1f.isLt
      -- Short walk in S.graph between ψ(special) and u1 (length ≤ 2*Dr*a)
      have hcd_img : cyclicDist v (ψ special) u1 ≤ 2 * Dr * a := by
        have h1 : (ψ special).val ≤ 2 * Dr * a := by
          rw [heq_sp, ← hm0_eq]
          exact Nat.mul_le_mul_right a (by omega)
        have h2 : u1.val ≤ 2 * Dr * a := by
          change 2 * m1 * a ≤ 2 * Dr * a
          exact Nat.mul_le_mul_right a (by omega)
        unfold cyclicDist
        have hlt_v : (ψ special).val < v ∧ u1.val < v := ⟨(ψ special).isLt, u1.isLt⟩
        by_cases hle : u1.val ≤ (ψ special).val
        · have hx : (ψ special).val + v - u1.val = ((ψ special).val - u1.val) + v := by omega
          have : ((ψ special).val + v - u1.val) % v = (ψ special).val - u1.val := by
            rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hx : u1.val + v - (ψ special).val = (u1.val - (ψ special).val) + v := by omega
          have : (u1.val + v - (ψ special).val) % v = u1.val - (ψ special).val := by
            rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      obtain ⟨p, hp⟩ := hdist_le_cyclic (ψ special) u1
      have hp_len : p.length ≤ 2 * Dr * a := le_trans hp hcd_img
      -- Map p back via φ.symm to get a walk in S.graph between special and w1
      have hsym_inr : ∀ u : Fin v, ∃ u' : Fin v, φ.symm (.inr u) = .inr u' := by
        intro u
        cases h : φ.symm (.inr u) with
        | inl i =>
          have : i = 0 := Subsingleton.elim i 0
          subst this
          have : (Sum.inr u : Fin 1 ⊕ Fin v) = Sum.inl 0 := φ.symm.injective (h.trans hinv_inl.symm)
          cases this
        | inr u' => exact ⟨u', rfl⟩
      let ψ' : Fin v → Fin v := fun u => Classical.choose (hsym_inr u)
      have hψ'_spec : ∀ u : Fin v, φ.symm (.inr u) = .inr (ψ' u) :=
        fun u => Classical.choose_spec (hsym_inr u)
      have hψ'_adj : ∀ u w : Fin v, S.graph.Adj u w → S.graph.Adj (ψ' u) (ψ' w) := by
        intro u w h
        have := φ.symm.map_rel_iff.mpr (show H.graph.Adj (.inr u) (.inr w) from h)
        rw [hψ'_spec u, hψ'_spec w] at this
        exact this
      have hsrc : ψ' (ψ special) = special := by
        apply Sum.inr.inj
        rw [← hψ'_spec, ← hψ_spec, φ.symm_apply_apply]
      have hdst : ψ' u1 = w1 := by
        apply Sum.inr.inj
        rw [← hψ'_spec, hw1]
      let p' : S.graph.Walk (ψ' (ψ special)) (ψ' u1) := p.map ⟨ψ', fun {_ _} h => hψ'_adj _ _ h⟩
      have hdist_lo : cyclicDist v (ψ' (ψ special)) (ψ' u1) ≤ p'.length * Dmax :=
        cyclicDist_le_walk_length_mul S.short_chord p'
      have hdist_lo' : cyclicDist v special w1 ≤ p'.length * Dmax := by
        have hcd_eq : cyclicDist v special w1 = cyclicDist v (ψ' (ψ special)) (ψ' u1) := by
          rw [hsrc, hdst]
        exact le_trans hcd_eq.le hdist_lo
      have hp'_len : p'.length = p.length := by simp [p']
      -- Lower bound cyclicDist v special w1 ≥ (k/2 - 2*Dr) * a > 2*Dr*a*Dmax
      have hcd_lo : (k / 2 - 2 * Dr) * a ≤ cyclicDist v special w1 := by
        have hsp_v : special.val = (k / 2) * a := rfl
        have hw1_v : w1.val = 2 * mw1 * a := by rw [heq_w1, ← hmw1_eq]
        unfold cyclicDist
        have hmw_le : 2 * mw1 ≤ 2 * Dr := by omega
        have hle_k : 2 * mw1 ≤ k / 2 := le_trans hmw_le (le_of_lt hDr_lt_half)
        have hle_v : w1.val ≤ special.val := by
          rw [hsp_v, hw1_v]; exact Nat.mul_le_mul_right a hle_k
        have h1 : (special.val + v - w1.val) % v = special.val - w1.val := by
          have hx : special.val + v - w1.val = (special.val - w1.val) + v := by omega
          rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := special.isLt; omega)]
        have h2 : (w1.val + v - special.val) % v = w1.val + v - special.val := by
          exact Nat.mod_eq_of_lt (by have := special.isLt; omega)
        rw [h1, h2]
        have hsub1 : (k / 2 - 2 * Dr) * a ≤ special.val - w1.val := by
          rw [hsp_v, hw1_v, ← Nat.sub_mul]
          exact Nat.mul_le_mul_right a (by omega)
        have hsub2 : (k / 2 - 2 * Dr) * a ≤ w1.val + v - special.val := by
          have hk_ge : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
          have hv_ge : (k / 2) * a + (k / 2) * a ≤ v := by
            rw [hv_def, ← add_mul]; exact Nat.mul_le_mul_right a (by omega)
          rw [hsp_v, hw1_v]
          have hsub_le : k / 2 - 2 * Dr ≤ k / 2 := Nat.sub_le _ _
          have hle1 : (k / 2 - 2 * Dr) * a ≤ (k / 2) * a := Nat.mul_le_mul_right a hsub_le
          omega
        exact le_min hsub1 hsub2
      have hcontra : (k / 2 - 2 * Dr) * a ≤ 2 * Dr * a * Dmax := by
        calc
          (k / 2 - 2 * Dr) * a ≤ cyclicDist v special w1 := hcd_lo
          _ ≤ p'.length * Dmax := hdist_lo'
          _ = p.length * Dmax := by rw [hp'_len]
          _ ≤ 2 * Dr * a * Dmax := Nat.mul_le_mul_right Dmax hp_len
      have hlt_strict : 2 * Dr * a * Dmax < (k / 2 - 2 * Dr) * a := by
        have hk_eq : k / 2 = 50 * Dmax * Dr + 50 := by
          have hk2 : k = 2 * (50 * Dmax * Dr + 50) := by rw [hk_def]; ring
          rw [hk2]; exact Nat.mul_div_right _ (by norm_num)
        have hstep : 2 * Dr * Dmax < 50 * Dmax * Dr + 50 - 2 * Dr := by
          have hDr_le : 2 * Dr ≤ 2 * Dmax * Dr := by
            calc 2 * Dr = 2 * 1 * Dr := by ring
              _ ≤ 2 * Dmax * Dr := Nat.mul_le_mul_right Dr (Nat.mul_le_mul_left 2 hDmax_pos)
          have hpos_d : 1 ≤ Dmax * Dr := Nat.mul_pos hDmax_pos (by omega)
          have hsum_eq : 50 * Dmax * Dr = 50 * (Dmax * Dr) := by ring
          have hlhs_eq : 2 * Dr * Dmax = 2 * (Dmax * Dr) := by ring
          omega
        rw [hk_eq]
        calc 2 * Dr * a * Dmax = (2 * Dr * Dmax) * a := by ring
          _ < (50 * Dmax * Dr + 50 - 2 * Dr) * a := Nat.mul_lt_mul_of_pos_right hstep ha
      omega
    rw [hψ_spec special]
    congr 1; apply Fin.ext
    rw [heq_sp, hsp_eq]
  exact ⟨{
    v := v
    hv_pos := hv_pos
    rooted := H
    special := special
    root_adj_special := ⟨farBlk, Finset.mem_insert_self _ _, rfl⟩
    balanced_eq := hbal.1
    strict_balance := hbal.2
    two_connected := h2conn
    root_unique_max_deg := hroot_unique
    special_fixed := hspecial_fixed
  }⟩

/-- Existence of GraphH0 for every 1 ≤ a < b and v1 : Nat. -/
private lemma exists_graphH0 {a b v1 : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    Nonempty (GraphH0 a b v1) := by
  set q := (b - a) / a
  set Dmax := 3 * a * (q + 2)
  set k := 100 * Dmax * (v1 + 20) + 100
  set v := k * a
  let blk0 : Fin k := ⟨0, by omega⟩
  let blk1 : Fin k := ⟨k / 2, by omega⟩
  let rootBlocks : Finset (Fin k) := {blk0, blk1}
  have hblk_ne : blk0 ≠ blk1 := by
    intro h; have := congrArg Fin.val h; change 0 = k / 2 at this; omega
  have hno_adj : ∀ b1 ∈ rootBlocks, ∀ b2 ∈ rootBlocks, b2.val ≠ (b1.val + 1) % k := by
    intro b1 h1 b2 h2 heq
    simp only [rootBlocks, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> {
      simp only [blk0, blk1] at heq
      have h1lt : 1 < k := by omega
      have h2lt : k / 2 + 1 < k := by omega
      try rw [Nat.mod_eq_of_lt h1lt] at heq
      try rw [Nat.mod_eq_of_lt h2lt] at heq
      omega
    }
  have hcard_lt : 2 * rootBlocks.card < k := by
    rw [Finset.card_pair hblk_ne]; omega
  have hq_def : q = (b - a) / a := rfl
  have hDmax_def : Dmax = 3 * a * (q + 2) := rfl
  have hk_def : k = 100 * Dmax * (v1 + 20) + 100 := rfl
  have hv_def : v = k * a := rfl
  have hDmax_pos : 1 ≤ Dmax := by
    rw [hDmax_def]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) ha) (Nat.succ_pos _)
  have hk_large : k ≥ 12 * (q + 2) + 12 := by
    rw [hk_def, hDmax_def]
    have h1 : 3 * (q + 2) ≤ 3 * a * (q + 2) := by
      calc 3 * (q + 2) = 3 * 1 * (q + 2) := by ring
        _ ≤ 3 * a * (q + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ha)
    have h2 : 3 * a * (q + 2) * 20 ≤ 3 * a * (q + 2) * (v1 + 20) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 100 * (3 * a * (q + 2)) * (v1 + 20) = 100 * (3 * a * (q + 2) * (v1 + 20)) := by ring
    omega
  obtain ⟨S⟩ := exists_sturmianInterior ha hab rootBlocks hk_large hno_adj hcard_lt
  have hv_pos : 0 < v := by rw [hv_def]; exact Nat.mul_pos (by omega) ha
  let u0 : Fin v := ⟨0, hv_pos⟩
  let u1 : Fin v := ⟨(k / 2) * a, by rw [hv_def]; exact Nat.mul_lt_mul_of_pos_right (by omega) ha⟩
  let G : SimpleGraph (Fin 2 ⊕ Fin v) := {
    Adj := fun x y => match x, y with
      | .inl _, .inl _ => False
      | .inl 0, .inr u => u = u0
      | .inl 1, .inr u => u = u1
      | .inr u, .inl 0 => u = u0
      | .inr u, .inl 1 => u = u1
      | .inr u, .inr w => S.graph.Adj u w
    symm := ⟨by
      intro x y h
      cases x with
      | inl i =>
        fin_cases i <;> cases y <;> exact h
      | inr u =>
        cases y with
        | inl j => fin_cases j <;> exact h
        | inr w => exact S.graph.symm.symm _ _ h⟩
    loopless := ⟨by
      intro x h
      cases x with
      | inl i => fin_cases i <;> exact h
      | inr u => exact S.graph.loopless.irrefl u h⟩
  }
  letI : DecidableRel G.Adj := fun x y =>
    match x, y with
    | .inl _, .inl _ => isFalse id
    | .inl ⟨0, _⟩, .inr u => inferInstanceAs (Decidable (u = u0))
    | .inl ⟨1, _⟩, .inr u => inferInstanceAs (Decidable (u = u1))
    | .inr u, .inl ⟨0, _⟩ => inferInstanceAs (Decidable (u = u0))
    | .inr u, .inl ⟨1, _⟩ => inferInstanceAs (Decidable (u = u1))
    | .inr u, .inr w => S.decAdj u w
  let H : RootedGraph 2 v := {
    graph := G
    decAdj := inferInstance
    no_root_edge := fun _ _ h => h
  }
  have hu0_ne_u1 : u0 ≠ u1 := by
    intro h
    have hv0 : 0 = (k / 2) * a := congrArg Fin.val h
    have hpos : 0 < (k / 2) * a := Nat.mul_pos (by rw [hk_def]; omega) ha
    omega
  have hrootDeg_eq : ∀ u : Fin v,
      (H.rootDeg u : ℝ) = if ∃ blk ∈ rootBlocks, u.val = blk.val * a then 1 else 0 := by
    intro u
    unfold RootedGraph.rootDeg
    have hiff : (∃ blk ∈ rootBlocks, u.val = blk.val * a) ↔ u = u0 ∨ u = u1 := by
      simp only [rootBlocks, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        u0, u1, blk0, blk1, zero_mul]
      constructor
      · rintro ⟨blk, h1 | h2, heq⟩
        · left; rw [h1, zero_mul] at heq; exact heq
        · right; rw [h2] at heq; exact heq
      · rintro (h | h)
        · exact ⟨blk0, Or.inl rfl, by rw [show blk0.val = 0 from rfl, zero_mul]; exact h⟩
        · exact ⟨blk1, Or.inr rfl, h⟩
    by_cases h0 : u = u0
    · subst h0
      have hr : ∃ blk ∈ rootBlocks, u0.val = blk.val * a := hiff.mpr (Or.inl rfl)
      simp only [hr, ite_true]
      have hf : (Finset.univ.filter fun i : Fin 2 => H.graph.Adj (.inl i) (.inr u0)) = {0} := by
        ext i; fin_cases i <;> simp [H, G, hu0_ne_u1]
      rw [hf]; simp
    · by_cases h1 : u = u1
      · subst h1
        have hr : ∃ blk ∈ rootBlocks, u1.val = blk.val * a := hiff.mpr (Or.inr rfl)
        simp only [hr, ite_true]
        have hf : (Finset.univ.filter fun i : Fin 2 => H.graph.Adj (.inl i) (.inr u1)) = {1} := by
          ext i; fin_cases i <;> simp [H, G, hu0_ne_u1.symm]
        rw [hf]; simp
      · have hr : ¬∃ blk ∈ rootBlocks, u.val = blk.val * a := fun h =>
          (hiff.mp h).elim h0 h1
        simp only [hr, ite_false]
        have hf : (Finset.univ.filter fun i : Fin 2 => H.graph.Adj (.inl i) (.inr u)) = ∅ := by
          ext i; fin_cases i <;> simp [H, G, h0, h1]
        rw [hf]; simp
  have hbal := H.strictly_balanced_of_weights (b := b) ha (by omega) S.connected S.weight
    S.weight_zero S.weight_pos S.weight_symm (fun u => by
      rw [hrootDeg_eq u]; exact S.weight_sum u)
  -- Distance between root 0 and root 1 is > v1 + 10
  have hdist_gt : ∀ p : H.graph.Walk (.inl 0) (.inl 1), v1 + 3 * a + 20 < p.length := by
    intro p
    have hex_sub : ∀ {s t : Fin 2 ⊕ Fin v} (w : H.graph.Walk s t), t = .inl 1 →
        match s with
        | .inl 0 => ∃ q : S.graph.Walk u0 u1, q.length ≤ w.length
        | .inl 1 => True
        | .inr a0 => ∃ q : S.graph.Walk a0 u1, q.length ≤ w.length := by
      intro s t w
      induction w with
      | nil =>
        intro ht; subst ht; trivial
      | @cons s1 s2 t1 hadj w' ih =>
        intro ht
        have ih' := ih ht
        cases s1 with
        | inl i =>
          fin_cases i
          · cases s2 with
            | inl _ => exact hadj.elim
            | inr a1 =>
              have ha1 : a1 = u0 := hadj
              subst ha1
              rcases ih' with ⟨q, hq⟩
              exact ⟨q, by simp; omega⟩
          · trivial
        | inr a0 =>
          cases s2 with
          | inl j =>
            fin_cases j
            · have ha0 : a0 = u0 := hadj
              subst ha0
              rcases ih' with ⟨q, hq⟩
              exact ⟨q, by simp; omega⟩
            · have ha0 : a0 = u1 := hadj
              subst ha0
              exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
          | inr a1 =>
            have ha : S.graph.Adj a0 a1 := hadj
            rcases ih' with ⟨q, hq⟩
            exact ⟨SimpleGraph.Walk.cons ha q, by simp; omega⟩
    rcases hex_sub p rfl with ⟨q, hq⟩
    have hcd : cyclicDist v u0 u1 ≤ q.length * Dmax :=
      cyclicDist_le_walk_length_mul S.short_chord q
    have hcd_lo : (k / 2) * a ≤ cyclicDist v u0 u1 := by
      unfold cyclicDist
      have hu0v : u0.val = 0 := rfl
      have hu1v : u1.val = (k / 2) * a := rfl
      have hhalf_lt : (k / 2) * a < v := by
        rw [hv_def]; exact Nat.mul_lt_mul_of_pos_right (by rw [hk_def]; omega) ha
      have hhalf_le : (k / 2) * a ≤ v - (k / 2) * a := by
        have h2 : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
        have h3 : 2 * ((k / 2) * a) ≤ k * a := by
          calc 2 * ((k / 2) * a) = (2 * (k / 2)) * a := by ring
            _ ≤ k * a := Nat.mul_le_mul_right a h2
        rw [hv_def]; omega
      have h1 : (0 + v - (k / 2) * a) % v = v - (k / 2) * a := by
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      have h2 : ((k / 2) * a + v - 0) % v = (k / 2) * a := by
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hhalf_lt]
      rw [hu0v, hu1v, h1, h2]
      exact le_min hhalf_le le_rfl
    have hlt_strict : (v1 + 3 * a + 20) * Dmax < (k / 2) * a := by
      have hk_eq : k / 2 = 50 * Dmax * (v1 + 20) + 50 := by
        have hk2 : k = 2 * (50 * Dmax * (v1 + 20) + 50) := by rw [hk_def]; ring
        rw [hk2]; exact Nat.mul_div_right _ (by norm_num)
      rw [hk_eq]
      have h1 : (v1 + 20) * Dmax ≤ 50 * Dmax * (v1 + 20) := by
        have : (v1 + 20) * Dmax = 1 * Dmax * (v1 + 20) := by ring
        rw [this]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
      have h3 : (v1 + 3 * a + 20) * Dmax = (v1 + 20) * Dmax + 3 * a * Dmax := by ring
      have h4 : 3 * a * Dmax ≤ (49 * Dmax * (v1 + 20)) * a := by
        calc 3 * a * Dmax = (3 * Dmax) * a := by ring
          _ ≤ (49 * Dmax * (v1 + 20)) * a := Nat.mul_le_mul_right a (by
            calc 3 * Dmax = 3 * Dmax * 1 := by ring
              _ ≤ 49 * Dmax * (v1 + 20) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right Dmax (by norm_num)) (by omega))
      calc (v1 + 3 * a + 20) * Dmax
          = (v1 + 20) * Dmax + 3 * a * Dmax := h3
        _ < (1 * Dmax * (v1 + 20)) * a + (49 * Dmax * (v1 + 20)) * a + 50 * a := by
            have hle1 : (v1 + 20) * Dmax ≤ (1 * Dmax * (v1 + 20)) * a := by
              calc (v1 + 20) * Dmax = (1 * Dmax * (v1 + 20)) * 1 := by ring
                _ ≤ (1 * Dmax * (v1 + 20)) * a := Nat.mul_le_mul_left _ ha
            have h50 : 0 < 50 * a := by omega
            omega
        _ = (50 * Dmax * (v1 + 20) + 50) * a := by ring
    have hmul : (v1 + 3 * a + 20) * Dmax < p.length * Dmax := by
      calc
        (v1 + 3 * a + 20) * Dmax < (k / 2) * a := hlt_strict
        _ ≤ cyclicDist v u0 u1 := hcd_lo
        _ ≤ q.length * Dmax := hcd
        _ ≤ p.length * Dmax := Nat.mul_le_mul_right Dmax hq
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨{
    v := v
    hv_pos := hv_pos
    rooted := H
    r1_nbr := u0
    r2_nbr := u1
    r1_adj := rfl
    r2_adj := rfl
    r1_unique_nbr := by
      intro z hz; cases z with
      | inl _ => exact hz.elim
      | inr u => exact congrArg Sum.inr hz
    r2_unique_nbr := by
      intro z hz; cases z with
      | inl _ => exact hz.elim
      | inr u => exact congrArg Sum.inr hz
    balanced_eq := hbal.1
    strict_balance := hbal.2
    interior_conn := S.connected
    interior_contains_cycle := S.contains_cycle
    interior_edge_cut := S.edge_cut_ge_three
    dist_gt := hdist_gt
    v_gt := by
      rw [hv_def]
      have h1 : v1 + 20 ≤ Dmax * (v1 + 20) := Nat.le_mul_of_pos_left _ hDmax_pos
      have h2 : Dmax * (v1 + 20) ≤ 100 * Dmax * (v1 + 20) := by
        calc Dmax * (v1 + 20) = 1 * (Dmax * (v1 + 20)) := by ring
          _ ≤ 100 * (Dmax * (v1 + 20)) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 100 * Dmax * (v1 + 20) := by ring
      calc v1 + 20 < k := by rw [hk_def]; omega
        _ ≤ k * a := Nat.le_mul_of_pos_right k ha
  }⟩

private def offDiagPairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e : Sym2 (Fin n) => ¬e.IsDiag)

private lemma mem_offDiagPairs {n : ℕ} (e : Sym2 (Fin n)) :
    e ∈ offDiagPairs n ↔ ¬e.IsDiag := by
  simp [offDiagPairs]

/-- Simple graph on Fin n built from a finite edge set S. -/
private def mkGraph {n : ℕ} (S : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))

private lemma mkGraph_adj {n : ℕ} (S : Finset (Sym2 (Fin n))) (u w : Fin n) :
    (mkGraph S).Adj u w ↔ s(u, w) ∈ S ∧ u ≠ w := by
  change (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Adj u w ↔ s(u, w) ∈ S ∧ u ≠ w
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

private lemma mkGraph_adj_of_mem_offDiag {n : ℕ} {S : Finset (Sym2 (Fin n))}
    (hS : S ⊆ offDiagPairs n) (u w : Fin n) :
    (mkGraph S).Adj u w ↔ s(u, w) ∈ S := by
  rw [mkGraph_adj]
  refine ⟨And.left, fun h => ⟨h, fun heq => ?_⟩⟩
  subst heq
  have hnd := (mem_offDiagPairs (s(u, u) : Sym2 (Fin n))).mp (hS h)
  exact hnd (by simp [Sym2.mk_isDiag_iff])

/-- Edge set of an embedding f of a rooted graph H into Fin n. -/
private def rootedCopyEdges {r v n : ℕ} (H : RootedGraph r v)
    (f : Fin r ⊕ Fin v ↪ Fin n) : Finset (Sym2 (Fin n)) :=
  H.graph.edgeFinset.image (Sym2.map f)

private lemma rootedCopyEdges_sub_offDiag {r v n : ℕ} (H : RootedGraph r v)
    (f : Fin r ⊕ Fin v ↪ Fin n) : rootedCopyEdges H f ⊆ offDiagPairs n := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
  rw [mem_offDiagPairs]
  induction e0 using Sym2.ind with
  | _ x y =>
    have hnd : x ≠ y := H.graph.ne_of_adj (H.graph.mem_edgeFinset.mp he0)
    simp only [Sym2.map_pair_eq, Sym2.mk_isDiag_iff]
    exact fun h => hnd (f.injective h)

private lemma card_rootedCopyEdges {r v n : ℕ} (H : RootedGraph r v)
    (f : Fin r ⊕ Fin v ↪ Fin n) : (rootedCopyEdges H f).card = H.edgeCount := by
  unfold rootedCopyEdges RootedGraph.edgeCount
  exact Finset.card_image_of_injective _ (Sym2.map.injective f.injective)

/-- Embedding f is a copy of H inside G. -/
private def IsRootedCopy {r v n : ℕ} (H : RootedGraph r v)
    (G : SimpleGraph (Fin n)) (f : Fin r ⊕ Fin v ↪ Fin n) : Prop :=
  ∀ x y : Fin r ⊕ Fin v, H.graph.Adj x y → G.Adj (f x) (f y)
/-- Copies of H1 and H0 inside G. -/
private def IsCopyH1 {a b n : ℕ} (H1 : GraphH1 a b) (G : SimpleGraph (Fin n))
    (f : Fin 1 ⊕ Fin H1.v ↪ Fin n) : Prop :=
  IsRootedCopy H1.rooted G f

private def IsCopyH0 {a b v1 n : ℕ} (H0 : GraphH0 a b v1) (G : SimpleGraph (Fin n))
    (f : Fin 2 ⊕ Fin H0.v ↪ Fin n) : Prop :=
  IsRootedCopy H0.rooted G f
/-- Abstract rooted forest pattern with optional anchor set U, positive H0-edges,
forbidden H1-roots, and forbidden H0-pairs. -/
private structure TreePattern (a n : ℕ) where
  numRoot : ℕ
  hroot_pos : 1 ≤ numRoot
  numChild : ℕ
  parent : Fin numChild → Fin (numRoot + numChild)
  parent_lt : ∀ c : Fin numChild, (parent c).val < numRoot + c.val
  U : Finset (Fin n)
  posH0 : Finset (Fin (numRoot + numChild) × (Fin (numRoot + numChild) ⊕ Fin n))
  posH0_in_U : ∀ e ∈ posH0, ∀ u : Fin n, e.2 = .inr u → u ∈ U
  posH0_ne : ∀ e ∈ posH0, e.2 ≠ .inl e.1
  forbH1 : Finset (Fin (numRoot + numChild))
  forbH0 : Finset (Fin (numRoot + numChild) × (Fin (numRoot + numChild) ⊕ Fin n))
  forbH0_in_U : ∀ e ∈ forbH0, ∀ u : Fin n, e.2 = .inr u → u ∈ U
  forbH0_ne : ∀ e ∈ forbH0, e.2 ≠ .inl e.1
  forbH0_disj : ∀ e ∈ forbH0, e ∉ posH0 ∧
    (match e.2 with | .inl q => (q, .inl e.1) ∉ posH0 | .inr _ => True)
  girth_gt : ∀ e ∈ posH0, ∀ (q : Fin (numRoot + numChild)), e.2 = .inl q →
    ∀ w : (SimpleGraph.fromRel (fun x y : Fin (numRoot + numChild) =>
      ∃ c : Fin numChild, (x = parent c ∧ y = ⟨numRoot + c.val, by omega⟩))).Walk e.1 q,
      3 * a + 10 < w.length

private def TreePattern.childIdx {a n : ℕ} (P : TreePattern a n) (c : Fin P.numChild) :
    Fin (P.numRoot + P.numChild) :=
  ⟨P.numRoot + c.val, by omega⟩

private def TreePattern.baseGraph {a n : ℕ} (P : TreePattern a n) :
    SimpleGraph (Fin (P.numRoot + P.numChild)) :=
  SimpleGraph.fromRel (fun x y : Fin (P.numRoot + P.numChild) =>
    ∃ c : Fin P.numChild, x = P.parent c ∧ y = P.childIdx c)

private lemma TreePattern.baseGraph_adj_iff {a n : ℕ} (P : TreePattern a n)
    (x y : Fin (P.numRoot + P.numChild)) :
    P.baseGraph.Adj x y ↔
      ∃ c : Fin P.numChild, (x = P.parent c ∧ y = P.childIdx c) ∨ (y = P.parent c ∧ x = P.childIdx c) := by
  unfold TreePattern.baseGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨c, h⟩ | ⟨c, h⟩⟩
    · exact ⟨c, Or.inl h⟩
    · exact ⟨c, Or.inr h⟩
  · rintro ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨?_, Or.inl ⟨c, rfl, rfl⟩⟩
      intro h; have hv := congrArg Fin.val h; have hlt := P.parent_lt c
      change (P.parent c).val = P.numRoot + c.val at hv; omega
    · refine ⟨?_, Or.inr ⟨c, rfl, rfl⟩⟩
      intro h; have hv := congrArg Fin.val h; have hlt := P.parent_lt c
      change P.numRoot + c.val = (P.parent c).val at hv; omega

/-- Non-special interior vertices of H1. -/
private abbrev H1NonSpec {a b : ℕ} (H1 : GraphH1 a b) : Type :=
  {u : Fin H1.v // u ≠ H1.special}

private lemma card_H1NonSpec {a b : ℕ} (H1 : GraphH1 a b) :
    Fintype.card (H1NonSpec H1) = H1.v - 1 := by
  have h1 : Fintype.card (H1NonSpec H1) = ({H1.special}ᶜ : Finset (Fin H1.v)).card := by
    rw [Fintype.card_of_subtype ({H1.special}ᶜ : Finset (Fin H1.v)) (fun u => by simp)]
  rw [h1, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]

/-- Canonical vertex type of the positive realization graph Omega_pos(P). -/
private abbrev OmegaV {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) : Type :=
  Fin (P.numRoot + P.numChild) ⊕ (Fin P.numChild × H1NonSpec H1) ⊕ (P.posH0 × Fin H0.v)

/-- The H1-copy embedding associated to child c under a pattern embedding φ. -/
private def h1MapOf {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n) (c : Fin P.numChild) :
    Fin 1 ⊕ Fin H1.v ↪ Fin n where
  toFun
    | .inl _ => φ (.inl (P.parent c))
    | .inr u =>
      if h : u = H1.special then φ (.inl (P.childIdx c))
      else φ (.inr (.inl (c, ⟨u, h⟩)))
  inj' := by
    intro x y hxy
    have hpar_ne_child : P.parent c ≠ P.childIdx c := by
      intro h; have hv := congrArg Fin.val h; have hlt := P.parent_lt c
      change (P.parent c).val = P.numRoot + c.val at hv; omega
    cases x with
    | inl i =>
      have : i = 0 := Subsingleton.elim i 0; subst this
      cases y with
      | inl j => have : j = 0 := Subsingleton.elim j 0; subst this; rfl
      | inr u =>
        dsimp only at hxy
        by_cases hu : u = H1.special
        · rw [dif_pos hu] at hxy
          exact (hpar_ne_child (Sum.inl.inj (φ.injective hxy))).elim
        · rw [dif_neg hu] at hxy
          cases φ.injective hxy
    | inr u1 =>
      dsimp only at hxy
      cases y with
      | inl j =>
        have : j = 0 := Subsingleton.elim j 0; subst this
        by_cases hu : u1 = H1.special
        · rw [dif_pos hu] at hxy
          exact (hpar_ne_child (Sum.inl.inj (φ.injective hxy)).symm).elim
        · rw [dif_neg hu] at hxy
          cases φ.injective hxy
      | inr u2 =>
        dsimp only at hxy
        by_cases h1 : u1 = H1.special <;> by_cases h2 : u2 = H1.special
        · rw [h1, h2]
        · rw [dif_pos h1, dif_neg h2] at hxy; cases φ.injective hxy
        · rw [dif_neg h1, dif_pos h2] at hxy; cases φ.injective hxy
        · rw [dif_neg h1, dif_neg h2] at hxy
          have := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (φ.injective hxy)))).2
          exact congrArg Sum.inr (congrArg Subtype.val this)

private lemma RootedGraph.subEdgeCount_empty {r v : ℕ} (H : RootedGraph r v) :
    H.subEdgeCount ∅ = 0 := by
  unfold RootedGraph.subEdgeCount
  letI := Classical.decPred (fun e : Sym2 (Fin r ⊕ Fin v) =>
    ∀ x ∈ e, match x with
      | .inl _ => True
      | .inr u => u ∈ (∅ : Finset (Fin v)))
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hall
  induction e using Sym2.ind with
  | _ x y =>
    have h1 := hall x (by simp); have h2 := hall y (by simp)
    cases x <;> cases y <;> simp at h1 h2
    exact H.no_root_edge _ _ (H.graph.mem_edgeFinset.mp he)

private lemma h1MapOf_inl {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n) (c : Fin P.numChild) (i : Fin 1) :
    h1MapOf H1 H0 P φ c (.inl i) = φ (.inl (P.parent c)) := rfl

private lemma h1MapOf_inr_spec {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n) (c : Fin P.numChild) :
    h1MapOf H1 H0 P φ c (.inr H1.special) = φ (.inl (P.childIdx c)) := by
  change (if h : H1.special = H1.special then φ (.inl (P.childIdx c)) else _) = _
  rw [dif_pos rfl]

private lemma h1MapOf_inr_ne {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n) (c : Fin P.numChild)
    {u : Fin H1.v} (hu : u ≠ H1.special) :
    h1MapOf H1 H0 P φ c (.inr u) = φ (.inr (.inl (c, ⟨u, hu⟩))) := by
  change (if h : u = H1.special then _ else φ (.inr (.inl (c, ⟨u, h⟩)))) = _
  rw [dif_neg hu]

/-- The H0-copy embedding associated to a positive edge e ∈ P.posH0 under φ (range disjoint from U). -/
private def h0MapOf {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n)
    (hdisj : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U) (e : P.posH0) :
    Fin 2 ⊕ Fin H0.v ↪ Fin n where
  toFun
    | .inl ⟨0, _⟩ => φ (.inl e.val.1)
    | .inl ⟨1, _⟩ => match e.val.2 with
      | .inl q => φ (.inl q)
      | .inr u => u
    | .inr w => φ (.inr (.inr (e, w)))
  inj' := by
    intro x y hxy
    cases x with
    | inl i =>
      fin_cases i
      · cases y with
        | inl j =>
          fin_cases j
          · rfl
          · dsimp only at hxy
            cases he2 : e.val.2 with
            | inl q =>
              rw [he2] at hxy
              have : e.val.1 = q := Sum.inl.inj (φ.injective hxy)
              exact (P.posH0_ne e.val e.property (by rw [he2, this])).elim
            | inr u =>
              rw [he2] at hxy
              exact (hdisj (.inl e.val.1) (hxy ▸ P.posH0_in_U e.val e.property u he2)).elim
        | inr w => dsimp only at hxy; cases φ.injective hxy
      · cases y with
        | inl j =>
          fin_cases j
          · dsimp only at hxy
            cases he2 : e.val.2 with
            | inl q =>
              rw [he2] at hxy
              have : q = e.val.1 := Sum.inl.inj (φ.injective hxy)
              exact (P.posH0_ne e.val e.property (by rw [he2, this])).elim
            | inr u =>
              rw [he2] at hxy
              exact (hdisj (.inl e.val.1) (hxy.symm ▸ P.posH0_in_U e.val e.property u he2)).elim
          · rfl
        | inr w =>
          dsimp only at hxy
          cases he2 : e.val.2 with
          | inl q => rw [he2] at hxy; cases φ.injective hxy
          | inr u =>
            rw [he2] at hxy
            exact (hdisj (.inr (.inr (e, w))) (hxy.symm ▸ P.posH0_in_U e.val e.property u he2)).elim
    | inr w1 =>
      cases y with
      | inl j =>
        fin_cases j
        · dsimp only at hxy; cases φ.injective hxy
        · dsimp only at hxy
          cases he2 : e.val.2 with
          | inl q => rw [he2] at hxy; cases φ.injective hxy
          | inr u =>
            rw [he2] at hxy
            exact (hdisj (.inr (.inr (e, w1))) (hxy ▸ P.posH0_in_U e.val e.property u he2)).elim
      | inr w2 =>
        dsimp only at hxy
        exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (φ.injective hxy)))).2

private lemma h0MapOf_inl0 {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n)
    (hdisj : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U) (e : P.posH0) :
    h0MapOf H1 H0 P φ hdisj e (.inl 0) = φ (.inl e.val.1) := rfl

private lemma h0MapOf_inl1 {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n)
    (hdisj : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U) (e : P.posH0) :
    h0MapOf H1 H0 P φ hdisj e (.inl 1) =
      match e.val.2 with | .inl q => φ (.inl q) | .inr u => u := rfl

private lemma h0MapOf_inr {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n)
    (hdisj : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U) (e : P.posH0) (w : Fin H0.v) :
    h0MapOf H1 H0 P φ hdisj e (.inr w) = φ (.inr (.inr (e, w))) := rfl

/-- Total edge set of the positive realization of P under φ. -/
private def omegaEdges {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n)
    (hdisj : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U) : Finset (Sym2 (Fin n)) :=
  (Finset.univ.biUnion (fun c : Fin P.numChild => rootedCopyEdges H1.rooted (h1MapOf H1 H0 P φ c))) ∪
  (Finset.univ.biUnion (fun e : P.posH0 => rootedCopyEdges H0.rooted (h0MapOf H1 H0 P φ hdisj e)))

private lemma omegaEdges_sub_offDiag {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n)
    (hdisj : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U) :
    omegaEdges H1 H0 P φ hdisj ⊆ offDiagPairs n :=
  Finset.union_subset
    (Finset.biUnion_subset.mpr fun _ _ => rootedCopyEdges_sub_offDiag _ _)
    (Finset.biUnion_subset.mpr fun _ _ => rootedCopyEdges_sub_offDiag _ _)

/-- Exact edge count of omegaEdges = numChild * e1 + posH0.card * e0 (all copies are edge-disjoint). -/
private lemma two_conn_block_cut {V W : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (G : SimpleGraph W)
    (hcard : 3 ≤ Fintype.card V)
    (h2conn : ∀ x : V, (H.induce {z | z ≠ x}).Connected)
    (f : V ↪ W) (hf : ∀ x y : V, H.Adj x y → G.Adj (f x) (f y))
    (S : Set W) (vcut : W)
    (hsep : ∀ u w : W, u ∈ S → w ∉ S → G.Adj u w → u = vcut ∨ w = vcut) :
    (∀ x : V, f x ∈ S ∨ f x = vcut) ∨ (∀ x : V, f x ∉ S ∨ f x = vcut) := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx_not, hx_ne⟩, ⟨y, hy_in, hy_ne⟩⟩ := h
  have hwalk_cross : ∀ {s t : V} (p : H.Walk s t),
      f s ∈ S → f t ∉ S → ∃ z : V, f z = vcut ∧ z ∈ p.support := by
    intro s t p
    induction p with
    | nil => intro hs ht; exact (ht hs).elim
    | @cons s1 s2 t1 hadj p' ih =>
      intro hs1 ht1
      by_cases hs2 : f s2 ∈ S
      · rcases ih hs2 ht1 with ⟨z, hz, hm⟩
        exact ⟨z, hz, List.mem_cons_of_mem _ hm⟩
      · rcases hsep (f s1) (f s2) hs1 hs2 (hf s1 s2 hadj) with h1 | h2
        · exact ⟨s1, h1, List.mem_cons_self⟩
        · exact ⟨s2, h2, List.mem_cons_of_mem _ p'.start_mem_support⟩
  have hhas_w : ∃ w : V, w ≠ x ∧ w ≠ y := by
    have hlt : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
      have h1 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  rcases hhas_w with ⟨w, hwx, hwy⟩
  obtain ⟨p0⟩ := (h2conn w).preconnected ⟨y, hwy.symm⟩ ⟨x, hwx.symm⟩
  let p0' : H.Walk y x := p0.map ⟨Subtype.val, fun h => h⟩
  obtain ⟨z, hz, _⟩ := hwalk_cross p0' hy_in hx_not
  have hyz : y ≠ z := fun h => hy_ne (h ▸ hz)
  have hxz : x ≠ z := fun h => hx_ne (h ▸ hz)
  obtain ⟨p1⟩ := (h2conn z).preconnected ⟨y, hyz⟩ ⟨x, hxz⟩
  let p1' : H.Walk y x := p1.map ⟨Subtype.val, fun h => h⟩
  obtain ⟨z', hz', hm⟩ := hwalk_cross p1' hy_in hx_not
  have hmem_sub : ∃ u ∈ p1.support, u.val = z' := by
    rw [SimpleGraph.Walk.support_map] at hm
    rcases List.mem_map.mp hm with ⟨u, hu, heq⟩
    exact ⟨u, hu, heq⟩
  rcases hmem_sub with ⟨u, _, hu_eq⟩
  exact u.property (hu_eq.trans (f.injective (hz'.trans hz.symm)))

/-- In a 2-connected graph H, given x with f x ∈ Sint and y with f y ∉ Sint ∪ {p, q},
if {p, q} separates Sint from Sintᶜ in G, then G[Sint ∪ {p, q}] contains a simple path from p to q
of length < |V(H)|. -/
private lemma two_cut_no_short_entry {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W)
    (hcard : 3 ≤ Fintype.card V)
    (h2conn : ∀ x : V, (H.induce {z | z ≠ x}).Connected)
    (f : V ↪ W) (hf : ∀ x y : V, H.Adj x y → G.Adj (f x) (f y))
    (Sint : Finset W) (p q : W) (hp_not : p ∉ Sint) (hq_not : q ∉ Sint)
    (hsep : ∀ u w : W, u ∈ Sint → w ∉ Sint → G.Adj u w → w = p ∨ w = q)
    (hdist : ∀ (path : G.Walk p q), path.IsPath →
      (∀ z ∈ path.support, z ∈ Sint ∨ z = p ∨ z = q) →
      Fintype.card V ≤ path.length)
    (x y : V) (hx : f x ∈ Sint) (hy : f y ∉ Sint) (hyp : f y ≠ p) (hyq : f y ≠ q) : False := by
  have hfirst_exit : ∀ {s t : V} (w : H.Walk s t), f s ∈ Sint → f t ∉ Sint →
      ∃ (e : W) (pw : G.Walk (f s) e),
        (e = p ∨ e = q) ∧
        (∀ z ∈ pw.support, z ∈ Sint ∨ z = e) ∧
        (∀ z ∈ pw.support, z ∈ w.support.map f) := by
    intro s t w
    induction w with
    | nil => intro hs ht; exact (ht hs).elim
    | @cons s1 s2 t1 hadj w' ih =>
      intro hs1 ht1
      by_cases hs2 : f s2 ∈ Sint
      · rcases ih hs2 ht1 with ⟨e, pw, he, hsup, hrg⟩
        refine ⟨e, SimpleGraph.Walk.cons (hf s1 s2 hadj) pw, he, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Or.inl hs1
          · exact hsup z hz'
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hrg z hz')
      · have he : f s2 = p ∨ f s2 = q := hsep (f s1) (f s2) hs1 hs2 (hf s1 s2 hadj)
        refine ⟨f s2, SimpleGraph.Walk.cons (hf s1 s2 hadj) .nil, he, ?_, ?_⟩
        · intro z hz
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact Or.inl hs1
          · exact Or.inr rfl
        · intro z hz
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := f) w'.start_mem_support)
  have hreach_one : ∀ (a b : W), (a = p ∧ b = q) ∨ (a = q ∧ b = p) →
      ∃ pw : G.Walk (f x) a,
        (∀ z ∈ pw.support, z ∈ Sint ∨ z = a) ∧ (∀ z ∈ pw.support, z ∈ Set.range f) := by
    intro a b hab
    by_cases hb_in : ∃ zb : V, f zb = b
    · rcases hb_in with ⟨zb, hzb⟩
      have hx_ne : x ≠ zb := fun h => by
        have h1 : f x = b := h ▸ hzb
        rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hq_not (h1 ▸ hx)
        · exact hp_not (h1 ▸ hx)
      have hy_ne : y ≠ zb := fun h => by
        have h1 : f y = b := h ▸ hzb
        rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hyq h1
        · exact hyp h1
      obtain ⟨w⟩ := (h2conn zb).preconnected ⟨x, hx_ne⟩ ⟨y, hy_ne⟩
      let w' : H.Walk x y := w.map ⟨Subtype.val, fun h => h⟩
      rcases hfirst_exit w' hx hy with ⟨e, pw, he, hsup, hrg⟩
      have he_eq : e = a := by
        have hmem_e := hrg e pw.end_mem_support
        rcases List.mem_map.mp hmem_e with ⟨ze, hze_sup, hze_eq⟩
        have hnot_b : e ≠ b := by
          intro heb
          have hze_zb : ze = zb := f.injective (hze_eq.trans (heb.trans hzb.symm))
          rw [SimpleGraph.Walk.support_map] at hze_sup
          rcases List.mem_map.mp hze_sup with ⟨u, _, hu⟩
          exact u.property (hu.trans hze_zb)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he.resolve_right hnot_b
        · exact he.resolve_left hnot_b
      subst he_eq
      exact ⟨pw, hsup, fun z hz => by
        rcases List.mem_map.mp (hrg z hz) with ⟨v, _, rfl⟩; exact ⟨v, rfl⟩⟩
    · have hhas_w : ∃ w0 : V, w0 ≠ x ∧ w0 ≠ y := by
        have hlt : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
          have h1 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ]; omega
        obtain ⟨w0, _, hw0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw0
        exact ⟨w0, hw0.1, hw0.2⟩
      rcases hhas_w with ⟨w0, h1, h2⟩
      obtain ⟨ww⟩ := (h2conn w0).preconnected ⟨x, h1.symm⟩ ⟨y, h2.symm⟩
      let w' : H.Walk x y := ww.map ⟨Subtype.val, fun h => h⟩
      rcases hfirst_exit w' hx hy with ⟨e, pw, he, hsup, hrg⟩
      have hnot_b : e ≠ b := fun heb => by
        rcases List.mem_map.mp (hrg e pw.end_mem_support) with ⟨v, _, hv⟩
        exact hb_in ⟨v, hv.trans heb⟩
      have he_eq : e = a := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he.resolve_right hnot_b
        · exact he.resolve_left hnot_b
      subst he_eq
      exact ⟨pw, hsup, fun z hz => by
        rcases List.mem_map.mp (hrg z hz) with ⟨v, _, rfl⟩; exact ⟨v, rfl⟩⟩
  rcases hreach_one p q (Or.inl ⟨rfl, rfl⟩) with ⟨pw, hp_sup, hp_rg⟩
  rcases hreach_one q p (Or.inr ⟨rfl, rfl⟩) with ⟨qw, hq_sup, hq_rg⟩
  let full : G.Walk p q := pw.reverse.append qw
  let path := full.toPath
  have hsup_sub : ∀ z ∈ path.val.support, z ∈ Sint ∨ z = p ∨ z = q := by
    intro z hz
    have h1 := SimpleGraph.Walk.support_toPath_subset full hz
    rw [SimpleGraph.Walk.support_append] at h1
    rcases List.mem_append.mp h1 with hL | hR
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hL
      rcases hp_sup z hL with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hq_sup z (List.mem_of_mem_tail hR) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  have hrg_sub : ∀ z ∈ path.val.support, z ∈ Set.range f := by
    intro z hz
    have h1 := SimpleGraph.Walk.support_toPath_subset full hz
    rw [SimpleGraph.Walk.support_append] at h1
    rcases List.mem_append.mp h1 with hL | hR
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hL
      exact hp_rg z hL
    · exact hq_rg z (List.mem_of_mem_tail hR)
  have hcard_le : path.val.support.length ≤ Fintype.card V := by
    have hnd : path.val.support.Nodup := path.property.support_nodup
    have hsub_fin : path.val.support.toFinset ⊆ Finset.univ.image f := by
      intro z hz
      rcases hrg_sub z (List.mem_toFinset.mp hz) with ⟨v, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
    calc path.val.support.length
        = path.val.support.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub_fin
      _ = Fintype.card V := by rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
  have hlen_lt : path.val.length < Fintype.card V := by
    have := path.val.length_support
    omega
  exact not_le_of_gt hlen_lt (hdist path.val path.property hsup_sub)

/-- Strengthened version of two_cut_no_short_entry bounding the path length by
|{v | f v ∈ Sint}| + 1 instead of |V|. -/
private lemma two_cut_no_short_entry_ex {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W)
    (hcard : 3 ≤ Fintype.card V)
    (h2conn : ∀ x : V, (H.induce {z | z ≠ x}).Connected)
    (f : V ↪ W) (hf : ∀ x y : V, H.Adj x y → G.Adj (f x) (f y))
    (Sint : Finset W) (p q : W) (hp_not : p ∉ Sint) (hq_not : q ∉ Sint)
    (hsep : ∀ u w : W, u ∈ Sint → w ∉ Sint → G.Adj u w → w = p ∨ w = q)
    (x y : V) (hx : f x ∈ Sint) (hy : f y ∉ Sint) (hyp : f y ≠ p) (hyq : f y ≠ q) :
    ∃ (path : G.Walk p q), path.IsPath ∧
      (∀ z ∈ path.support, z ∈ Sint ∨ z = p ∨ z = q) ∧
      path.length ≤ (Finset.univ.filter (fun v : V => f v ∈ Sint)).card + 1 := by
  have hfirst_exit : ∀ {s t : V} (w : H.Walk s t), f s ∈ Sint → f t ∉ Sint →
      ∃ (e : W) (pw : G.Walk (f s) e),
        (e = p ∨ e = q) ∧
        (∀ z ∈ pw.support, z ∈ Sint ∨ z = e) ∧
        (∀ z ∈ pw.support, z ∈ w.support.map f) := by
    intro s t w
    induction w with
    | nil => intro hs ht; exact (ht hs).elim
    | @cons s1 s2 t1 hadj w' ih =>
      intro hs1 ht1
      by_cases hs2 : f s2 ∈ Sint
      · rcases ih hs2 ht1 with ⟨e, pw, he, hsup, hrg⟩
        refine ⟨e, SimpleGraph.Walk.cons (hf s1 s2 hadj) pw, he, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Or.inl hs1
          · exact hsup z hz'
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hrg z hz')
      · have he : f s2 = p ∨ f s2 = q := hsep (f s1) (f s2) hs1 hs2 (hf s1 s2 hadj)
        refine ⟨f s2, SimpleGraph.Walk.cons (hf s1 s2 hadj) .nil, he, ?_, ?_⟩
        · intro z hz
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact Or.inl hs1
          · exact Or.inr rfl
        · intro z hz
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := f) w'.start_mem_support)
  have hreach_one : ∀ (a b : W), (a = p ∧ b = q) ∨ (a = q ∧ b = p) →
      ∃ pw : G.Walk (f x) a,
        (∀ z ∈ pw.support, z ∈ Sint ∨ z = a) ∧ (∀ z ∈ pw.support, z ∈ Set.range f) := by
    intro a b hab
    by_cases hb_in : ∃ zb : V, f zb = b
    · rcases hb_in with ⟨zb, hzb⟩
      have hx_ne : x ≠ zb := fun h => by
        have h1 : f x = b := h ▸ hzb
        rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hq_not (h1 ▸ hx)
        · exact hp_not (h1 ▸ hx)
      have hy_ne : y ≠ zb := fun h => by
        have h1 : f y = b := h ▸ hzb
        rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hyq h1
        · exact hyp h1
      obtain ⟨w⟩ := (h2conn zb).preconnected ⟨x, hx_ne⟩ ⟨y, hy_ne⟩
      let w' : H.Walk x y := w.map ⟨Subtype.val, fun h => h⟩
      rcases hfirst_exit w' hx hy with ⟨e, pw, he, hsup, hrg⟩
      have he_eq : e = a := by
        have hmem_e := hrg e pw.end_mem_support
        rcases List.mem_map.mp hmem_e with ⟨ze, hze_sup, hze_eq⟩
        have hnot_b : e ≠ b := by
          intro heb
          have hze_zb : ze = zb := f.injective (hze_eq.trans (heb.trans hzb.symm))
          rw [SimpleGraph.Walk.support_map] at hze_sup
          rcases List.mem_map.mp hze_sup with ⟨u, _, hu⟩
          exact u.property (hu.trans hze_zb)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he.resolve_right hnot_b
        · exact he.resolve_left hnot_b
      subst he_eq
      exact ⟨pw, hsup, fun z hz => by
        rcases List.mem_map.mp (hrg z hz) with ⟨v, _, rfl⟩; exact ⟨v, rfl⟩⟩
    · have hhas_w : ∃ w0 : V, w0 ≠ x ∧ w0 ≠ y := by
        have hlt : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
          have h1 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ]; omega
        obtain ⟨w0, _, hw0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw0
        exact ⟨w0, hw0.1, hw0.2⟩
      rcases hhas_w with ⟨w0, h1, h2⟩
      obtain ⟨ww⟩ := (h2conn w0).preconnected ⟨x, h1.symm⟩ ⟨y, h2.symm⟩
      let w' : H.Walk x y := ww.map ⟨Subtype.val, fun h => h⟩
      rcases hfirst_exit w' hx hy with ⟨e, pw, he, hsup, hrg⟩
      have hnot_b : e ≠ b := fun heb => by
        rcases List.mem_map.mp (hrg e pw.end_mem_support) with ⟨v, _, hv⟩
        exact hb_in ⟨v, hv.trans heb⟩
      have he_eq : e = a := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he.resolve_right hnot_b
        · exact he.resolve_left hnot_b
      subst he_eq
      exact ⟨pw, hsup, fun z hz => by
        rcases List.mem_map.mp (hrg z hz) with ⟨v, _, rfl⟩; exact ⟨v, rfl⟩⟩
  rcases hreach_one p q (Or.inl ⟨rfl, rfl⟩) with ⟨pw, hp_sup, hp_rg⟩
  rcases hreach_one q p (Or.inr ⟨rfl, rfl⟩) with ⟨qw, hq_sup, hq_rg⟩
  let full : G.Walk p q := pw.reverse.append qw
  let path := full.toPath
  have hsup_sub : ∀ z ∈ path.val.support, z ∈ Sint ∨ z = p ∨ z = q := by
    intro z hz
    have h1 := SimpleGraph.Walk.support_toPath_subset full hz
    rw [SimpleGraph.Walk.support_append] at h1
    rcases List.mem_append.mp h1 with hL | hR
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hL
      rcases hp_sup z hL with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hq_sup z (List.mem_of_mem_tail hR) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  have hrg_sub : ∀ z ∈ path.val.support, z ∈ Set.range f := by
    intro z hz
    have h1 := SimpleGraph.Walk.support_toPath_subset full hz
    rw [SimpleGraph.Walk.support_append] at h1
    rcases List.mem_append.mp h1 with hL | hR
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hL
      exact hp_rg z hL
    · exact hq_rg z (List.mem_of_mem_tail hR)
  have hcard_le : path.val.support.length ≤
      (Finset.univ.filter (fun v : V => f v ∈ Sint)).card + 2 := by
    have hnd : path.val.support.Nodup := path.property.support_nodup
    have hsub_fin : path.val.support.toFinset ⊆
        insert p (insert q ((Finset.univ.filter (fun v : V => f v ∈ Sint)).image f)) := by
      intro z hz
      have hzm := List.mem_toFinset.mp hz
      rcases hsup_sub z hzm with hS | rfl | rfl
      · rcases hrg_sub z hzm with ⟨v, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)))
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    calc path.val.support.length
        = path.val.support.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (insert p (insert q ((Finset.univ.filter (fun v : V => f v ∈ Sint)).image f))).card :=
          Finset.card_le_card hsub_fin
      _ ≤ (insert q ((Finset.univ.filter (fun v : V => f v ∈ Sint)).image f)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ((Finset.univ.filter (fun v : V => f v ∈ Sint)).image f).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = (Finset.univ.filter (fun v : V => f v ∈ Sint)).card + 2 := by
          rw [Finset.card_image_of_injective _ f.injective]
  have hlen_le : path.val.length ≤ (Finset.univ.filter (fun v : V => f v ∈ Sint)).card + 1 := by
    have := path.val.length_support
    omega
  exact ⟨path.val, path.property, hsup_sub, hlen_le⟩

/-- The interior of H0 is 2-connected (it contains a Hamilton cycle on Fin H0.v, H0.v > 20). -/
private lemma GraphH0.interior_two_connected {a b v1 : ℕ} (H0 : GraphH0 a b v1) :
    ∀ u0 : Fin H0.v, (H0.rooted.interiorGraph.induce {z | z ≠ u0}).Connected := by
  intro u0
  have hv_pos : 0 < H0.v := H0.hv_pos
  have hv2 : 2 ≤ H0.v := by have := H0.v_gt; omega
  have hne_nxt : (⟨(u0.val + 1) % H0.v, Nat.mod_lt _ hv_pos⟩ : Fin H0.v) ≠ u0 := by
    intro h; have hv1 : (u0.val + 1) % H0.v = u0.val := congrArg Fin.val h
    have hlt := u0.isLt
    by_cases h1 : u0.val + 1 < H0.v
    · rw [Nat.mod_eq_of_lt h1] at hv1; omega
    · rw [show u0.val + 1 = H0.v by omega, Nat.mod_self] at hv1; omega
  haveI : Nonempty {z : Fin H0.v | z ≠ u0} := ⟨⟨⟨(u0.val + 1) % H0.v, Nat.mod_lt _ hv_pos⟩, hne_nxt⟩⟩
  have hcyc : ∀ (m : ℕ) (hm : m < H0.v - 1),
      (H0.rooted.interiorGraph.induce {z | z ≠ u0}).Reachable
        ⟨⟨(u0.val + 1) % H0.v, Nat.mod_lt _ hv_pos⟩, hne_nxt⟩
        ⟨⟨(u0.val + 1 + m) % H0.v, Nat.mod_lt _ hv_pos⟩, by
          intro h; have hv1 : (u0.val + 1 + m) % H0.v = u0.val := congrArg Fin.val h
          have hlt := u0.isLt
          by_cases h1 : u0.val + 1 + m < H0.v
          · rw [Nat.mod_eq_of_lt h1] at hv1; omega
          · have hsub : u0.val + 1 + m - H0.v < H0.v := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hv1; omega⟩ := by
    intro m; induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      apply H0.interior_contains_cycle
      left
      change (u0.val + 1 + (m + 1)) % H0.v = ((u0.val + 1 + m) % H0.v + 1) % H0.v
      rw [Nat.add_mod ((u0.val + 1 + m) % H0.v), Nat.mod_mod, ← Nat.add_mod]
      exact congrArg (· % H0.v) (by omega)
  have hreach : ∀ u : Fin H0.v, (hu : u ≠ u0) →
      (H0.rooted.interiorGraph.induce {z | z ≠ u0}).Reachable
        ⟨⟨(u0.val + 1) % H0.v, Nat.mod_lt _ hv_pos⟩, hne_nxt⟩ ⟨u, hu⟩ := by
    intro u hu
    have hlt_u := u.isLt; have hlt_0 := u0.isLt
    let m := (u.val + H0.v - u0.val - 1) % H0.v
    have hne_v : u.val ≠ u0.val := fun h => hu (Fin.ext h)
    have hm_lt : m < H0.v - 1 := by
      by_cases hgt : u0.val < u.val
      · change (u.val + H0.v - u0.val - 1) % H0.v < H0.v - 1
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · change (u.val + H0.v - u0.val - 1) % H0.v < H0.v - 1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have heq_u : (u0.val + 1 + m) % H0.v = u.val := by
      change (u0.val + 1 + (u.val + H0.v - u0.val - 1) % H0.v) % H0.v = u.val
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hx : u0.val + 1 + (u.val + H0.v - u0.val - 1) = u.val + H0.v := by omega
      rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_u]
    have hr := hcyc m hm_lt
    convert hr using 1
    exact Subtype.ext (Fin.ext heq_u.symm)
  exact ⟨fun ⟨a1, ha1⟩ ⟨a2, ha2⟩ => (hreach a1 ha1).symm.trans (hreach a2 ha2)⟩

/-- Helper: every vertex in H1 has degree ≥ 2 (since H1 is 2-connected and |V(H1)| ≥ 3). -/
private lemma GraphH1.deg_ge_two {a b : ℕ} (H1 : GraphH1 a b) (x : Fin 1 ⊕ Fin H1.v) :
    2 ≤ (Finset.univ.filter fun y => H1.rooted.graph.Adj x y).card := by
  have hcard_ge3 : 3 ≤ Fintype.card (Fin 1 ⊕ Fin H1.v) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have hbal := H1.balanced_eq
    have hv_pos := H1.hv_pos
    -- H1 contains a vertex of degree ≥ 2 and interior is connected; if v = 1 then root has deg ≤ 1
    -- contradicting root_unique_max_deg? Actually if v = 1, edgeCount = b/a > 1, impossible for 2 vertices!
    by_contra hlt; push Not at hlt
    have hv1 : H1.v = 1 := by omega
    have hle1 : H1.rooted.edgeCount ≤ 1 := by
      unfold RootedGraph.edgeCount
      have hcard_off : (Finset.univ.filter (fun e : Sym2 (Fin 1 ⊕ Fin H1.v) => ¬e.IsDiag)).card ≤ 1 := by
        have hv0 : ∀ u : Fin H1.v, u = ⟨0, by omega⟩ := fun u => Fin.ext (by have := u.isLt; omega)
        have hsub : Finset.univ.filter (fun e : Sym2 (Fin 1 ⊕ Fin H1.v) => ¬e.IsDiag) ⊆
            {s(.inl 0, .inr ⟨0, by omega⟩)} := by
          intro e he
          induction e using Sym2.ind with
          | _ p q =>
            have hnd : p ≠ q := by simpa [Sym2.mk_isDiag_iff] using (Finset.mem_filter.mp he).2
            cases p with
            | inl i =>
              have : i = 0 := Subsingleton.elim i 0; subst this
              cases q with
              | inl j => exact (hnd (congrArg Sum.inl (Subsingleton.elim j 0).symm)).elim
              | inr u => rw [hv0 u]; simp
            | inr u =>
              cases q with
              | inl j =>
                have : j = 0 := Subsingleton.elim j 0; subst this
                rw [hv0 u]; simp [Sym2.eq_swap]
              | inr w => exact (hnd (congrArg Sum.inr ((hv0 u).trans (hv0 w).symm))).elim
        exact (Finset.card_le_card hsub).trans (by simp)
      refine le_trans (Finset.card_le_card fun e he => ?_) hcard_off
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, H1.rooted.graph.not_isDiag_of_mem_edgeSet (H1.rooted.graph.mem_edgeFinset.mp he)⟩
    have hdeg_r : (Finset.univ.filter (fun z => H1.rooted.graph.Adj (.inl 0) z)).card ≤ 1 := by
      have hsub : Finset.univ.filter (fun z => H1.rooted.graph.Adj (.inl 0) z) ⊆ {.inr ⟨0, by omega⟩} := by
        intro z _; cases z with
        | inl i => have : i = 0 := Subsingleton.elim i 0; subst this; simp at *
        | inr u => simp [show u = ⟨0, by omega⟩ from Fin.ext (by have := u.isLt; omega)]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hdeg_u := H1.root_unique_max_deg ⟨0, by omega⟩
    have hpos_u : 1 ≤ (Finset.univ.filter (fun z => H1.rooted.graph.Adj (.inr ⟨0, by omega⟩) z)).card := by
      have : H1.rooted.graph.Adj (.inl 0) (.inr H1.special) := H1.root_adj_special
      have hsp : H1.special = ⟨0, by omega⟩ := Fin.ext (by have := H1.special.isLt; omega)
      rw [hsp] at this
      exact Finset.card_pos.mpr ⟨.inl 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H1.rooted.graph.symm.symm _ _ this⟩⟩
    omega
  by_contra hlt; push Not at hlt
  have hle1 : (Finset.univ.filter fun y => H1.rooted.graph.Adj x y).card ≤ 1 := by omega
  have hhas : ∃ a b : Fin 1 ⊕ Fin H1.v, a ≠ x ∧ b ≠ x ∧ a ≠ b ∧
      ∀ y, H1.rooted.graph.Adj x y → y = a := by
    by_cases he : (Finset.univ.filter fun y => H1.rooted.graph.Adj x y).Nonempty
    · obtain ⟨a, ha⟩ := he
      have ha_ne : a ≠ x := (H1.rooted.graph.ne_of_adj (Finset.mem_filter.mp ha).2).symm
      have huniq : ∀ y, H1.rooted.graph.Adj x y → y = a := fun y hy =>
        Finset.card_le_one.mp hle1 y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) a ha
      have hlt' : ({x, a} : Finset (Fin 1 ⊕ Fin H1.v)).card < (Finset.univ : Finset (Fin 1 ⊕ Fin H1.v)).card := by
        calc ({x, a} : Finset (Fin 1 ⊕ Fin H1.v)).card ≤ 2 := Finset.card_le_two
          _ < Fintype.card (Fin 1 ⊕ Fin H1.v) := hcard_ge3
          _ = Finset.univ.card := rfl
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      exact ⟨a, b, ha_ne, hb.1, fun h => hb.2 h.symm, huniq⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at he
      have hlt' : ({x} : Finset (Fin 1 ⊕ Fin H1.v)).card < (Finset.univ : Finset (Fin 1 ⊕ Fin H1.v)).card := by
        calc ({x} : Finset (Fin 1 ⊕ Fin H1.v)).card = 1 := Finset.card_singleton x
          _ < Fintype.card (Fin 1 ⊕ Fin H1.v) := by omega
          _ = (Finset.univ : Finset (Fin 1 ⊕ Fin H1.v)).card := rfl
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
      have hlt'' : ({x, a} : Finset (Fin 1 ⊕ Fin H1.v)).card < (Finset.univ : Finset (Fin 1 ⊕ Fin H1.v)).card := by
        calc ({x, a} : Finset (Fin 1 ⊕ Fin H1.v)).card ≤ 2 := Finset.card_le_two
          _ < Fintype.card (Fin 1 ⊕ Fin H1.v) := hcard_ge3
          _ = (Finset.univ : Finset (Fin 1 ⊕ Fin H1.v)).card := rfl
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt''
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
      exact ⟨a, b, ha, hb.1, fun h => hb.2 h.symm, fun y hy => by
        have hm : y ∈ Finset.univ.filter (fun y => H1.rooted.graph.Adj x y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        rw [he] at hm; exact (Finset.notMem_empty _ hm).elim⟩
  rcases hhas with ⟨a, b, ha_ne, hb_ne, hab_ne, huniq⟩
  -- Deleting a disconnects x from b in H1
  obtain ⟨p⟩ := (H1.two_connected a).preconnected ⟨x, ha_ne.symm⟩ ⟨b, hab_ne.symm⟩
  cases p with
  | nil => exact hb_ne rfl
  | @cons _ s2 _ hadj _ =>
    have hs2_eq : s2.val = a := huniq s2.val hadj
    exact s2.property hs2_eq

/-- Union of fixed edges E_U on P.U and all planted omegaEdges(φ_r) for r ∈ I. -/
private def plantedEdges {a b n : ℕ} {ι : Type*} [DecidableEq ι]
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n)))
    (I : Finset ι) (φ : ι → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ I, ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U) : Finset (Sym2 (Fin n)) :=
  E_U ∪ I.biUnion fun r =>
    if hr : r ∈ I then omegaEdges H1 H0 P (φ r) (hdisjU r hr) else ∅

/-- Edge classification in plantedEdges. -/
private lemma plantedEdges_adj_cases {a b n : ℕ} {ι : Type*} [DecidableEq ι]
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (I : Finset ι) (φ : ι → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ I, ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U)
    {u w : Fin n}
    (hadj : (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)).Adj u w) :
    (u ∈ P.U ∧ w ∈ P.U) ∨
    (∃ r ∈ I, ∃ c : Fin P.numChild,
      s(u, w) ∈ rootedCopyEdges H1.rooted (h1MapOf H1 H0 P (φ r) c)) ∨
    (∃ r : ι, ∃ hr : r ∈ I, ∃ e : P.posH0,
      s(u, w) ∈ rootedCopyEdges H0.rooted (h0MapOf H1 H0 P (φ r) (hdisjU r hr) e)) := by
  have hm := ((mkGraph_adj _ u w).mp hadj).1
  rcases Finset.mem_union.mp hm with hU | hI
  · exact Or.inl ⟨hEU_in_U _ hU u (by simp), hEU_in_U _ hU w (by simp)⟩
  · rcases Finset.mem_biUnion.mp hI with ⟨r, hr, hrE⟩
    rw [dif_pos hr] at hrE
    rcases Finset.mem_union.mp hrE with h1 | h0
    · rcases Finset.mem_biUnion.mp h1 with ⟨c, _, hc⟩
      exact Or.inr (Or.inl ⟨r, hr, c, hc⟩)
    · rcases Finset.mem_biUnion.mp h0 with ⟨e, _, he⟩
      exact Or.inr (Or.inr ⟨r, hr, e, he⟩)

/-- Helper 1: Any edge of G_base touching an interior vertex of a planted H0-copy (r, e)
belongs to that H0-copy's own edge set, and corresponds to an H0.rooted.graph edge. -/
private lemma planted_H0_int_edge_mem {a b n : ℕ} {ι : Type*} [DecidableEq ι]
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (I : Finset ι) (φ : ι → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ I, ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U)
    (hpd : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ z1 z2 : OmegaV H1 H0 P, φ r1 z1 ≠ φ r2 z2)
    {r : ι} (hr : r ∈ I) (e : P.posH0) {w1 : Fin H0.v} {u2 : Fin n}
    (hadj : (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)).Adj
      (h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inr w1)) u2) :
    ∃ z2 : Fin 2 ⊕ Fin H0.v,
      H0.rooted.graph.Adj (.inr w1) z2 ∧
      h0MapOf H1 H0 P (φ r) (hdisjU r hr) e z2 = u2 := by
  let g0 := h0MapOf H1 H0 P (φ r) (hdisjU r hr) e
  rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U I φ hdisjU hadj with
    ⟨hU1, _⟩ | ⟨r', hr', c', hc'⟩ | ⟨r', hr', e', he'⟩
  · exact (hdisjU r hr (.inr (.inr (e, w1))) hU1).elim
  · rcases Finset.mem_image.mp hc' with ⟨ed, _, hed⟩
    have hm1 : g0 (.inr w1) ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_map.mp hm1 with ⟨z', _, hz'⟩
    cases z' with
    | inl _ =>
      rw [h1MapOf_inl] at hz'
      by_cases hrr : r' = r
      · subst hrr; cases (φ r').injective hz'
      · exact (hpd r' hr' r hr hrr _ _ hz').elim
    | inr u' =>
      by_cases hs : u' = H1.special
      · subst hs; rw [h1MapOf_inr_spec] at hz'
        by_cases hrr : r' = r
        · subst hrr; cases (φ r').injective hz'
        · exact (hpd r' hr' r hr hrr _ _ hz').elim
      · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hz'
        by_cases hrr : r' = r
        · subst hrr; cases (φ r').injective hz'
        · exact (hpd r' hr' r hr hrr _ _ hz').elim
  · rcases Finset.mem_image.mp he' with ⟨ed, hed_m, hed⟩
    have hm1 : g0 (.inr w1) ∈ Sym2.map (h0MapOf H1 H0 P (φ r') (hdisjU r' hr') e') ed := by
      rw [hed]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_map.mp hm1 with ⟨z', _, hz'⟩
    have hsame : r' = r ∧ e' = e := by
      cases z' with
      | inl i =>
        fin_cases i
        · change h0MapOf H1 H0 P (φ r') (hdisjU r' hr') e' (.inl 0) = g0 (.inr w1) at hz'
          rw [h0MapOf_inl0] at hz'
          by_cases hrr : r' = r
          · subst hrr; cases (φ r').injective hz'
          · exact (hpd r' hr' r hr hrr _ _ hz').elim
        · change h0MapOf H1 H0 P (φ r') (hdisjU r' hr') e' (.inl 1) = g0 (.inr w1) at hz'
          rw [h0MapOf_inl1] at hz'
          cases he2 : e'.val.2 with
          | inl _ =>
            simp only [he2] at hz'
            by_cases hrr : r' = r
            · subst hrr; cases (φ r').injective hz'
            · exact (hpd r' hr' r hr hrr _ _ hz').elim
          | inr u' =>
            simp only [he2] at hz'
            exact (hdisjU r hr (.inr (.inr (e, w1))) (hz'.symm ▸ P.posH0_in_U e'.val e'.property u' he2)).elim
      | inr w' =>
        rw [h0MapOf_inr] at hz'
        by_cases hrr : r' = r
        · subst hrr; exact ⟨rfl, (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj ((φ r').injective hz')))).1⟩
        · exact (hpd r' hr' r hr hrr _ _ hz').elim
    rcases hsame with ⟨rfl, rfl⟩
    induction ed using Sym2.ind with
    | _ a1 b1 =>
      have hadj0 : H0.rooted.graph.Adj a1 b1 := H0.rooted.graph.mem_edgeFinset.mp hed_m
      simp only [Sym2.map_mk, Sym2.eq_iff] at hed
      rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha1 : a1 = .inr w1 := g0.injective h1
        exact ⟨b1, ha1 ▸ hadj0, h2⟩
      · have hb1 : b1 = .inr w1 := g0.injective h2
        exact ⟨a1, H0.rooted.graph.symm.symm _ _ (hb1 ▸ hadj0), h1⟩

/-- Helper 2: Any edge of G_base touching a non-special interior vertex of a planted H1-copy (r, c)
belongs to that H1-copy's own edge set, and corresponds to an H1.rooted.graph edge. -/
private lemma planted_H1_int_edge_mem {a b n : ℕ} {ι : Type*} [DecidableEq ι]
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (I : Finset ι) (φ : ι → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ I, ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U)
    (hpd : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ z1 z2 : OmegaV H1 H0 P, φ r1 z1 ≠ φ r2 z2)
    {r : ι} (hr : r ∈ I) (c : Fin P.numChild) {u1 : H1NonSpec H1} {u2 : Fin n}
    (hadj : (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)).Adj
      (φ r (.inr (.inl (c, u1)))) u2) :
    ∃ z2 : Fin 1 ⊕ Fin H1.v,
      H1.rooted.graph.Adj (.inr u1.val) z2 ∧
      h1MapOf H1 H0 P (φ r) c z2 = u2 := by
  let g1 := h1MapOf H1 H0 P (φ r) c
  have hgu1 : g1 (.inr u1.val) = φ r (.inr (.inl (c, u1))) := h1MapOf_inr_ne H1 H0 P (φ r) c u1.property
  rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U I φ hdisjU hadj with
    ⟨hU1, _⟩ | ⟨r', hr', c', hc'⟩ | ⟨r', hr', e', he'⟩
  · exact (hdisjU r hr (.inr (.inl (c, u1))) hU1).elim
  · rcases Finset.mem_image.mp hc' with ⟨ed, hed_m, hed⟩
    have hm1 : φ r (.inr (.inl (c, u1))) ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by
      rw [hed]; simp
    rcases Sym2.mem_map.mp hm1 with ⟨z', _, hz'⟩
    have hsame : r' = r ∧ c' = c := by
      cases z' with
      | inl _ =>
        rw [h1MapOf_inl] at hz'
        by_cases hrr : r' = r
        · subst hrr; cases (φ r').injective hz'
        · exact (hpd r' hr' r hr hrr _ _ hz').elim
      | inr u' =>
        by_cases hs : u' = H1.special
        · subst hs; rw [h1MapOf_inr_spec] at hz'
          by_cases hrr : r' = r
          · subst hrr; cases (φ r').injective hz'
          · exact (hpd r' hr' r hr hrr _ _ hz').elim
        · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hz'
          by_cases hrr : r' = r
          · subst hrr; exact ⟨rfl, (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj ((φ r').injective hz')))).1⟩
          · exact (hpd r' hr' r hr hrr _ _ hz').elim
    rcases hsame with ⟨rfl, rfl⟩
    induction ed using Sym2.ind with
    | _ a1 b1 =>
      have hadj1 : H1.rooted.graph.Adj a1 b1 := H1.rooted.graph.mem_edgeFinset.mp hed_m
      simp only [Sym2.map_mk, Sym2.eq_iff] at hed
      rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha1 : a1 = .inr u1.val := g1.injective (h1.trans hgu1.symm)
        exact ⟨b1, ha1 ▸ hadj1, h2⟩
      · have hb1 : b1 = .inr u1.val := g1.injective (h2.trans hgu1.symm)
        exact ⟨a1, H1.rooted.graph.symm.symm _ _ (hb1 ▸ hadj1), h1⟩
  · rcases Finset.mem_image.mp he' with ⟨ed, _, hed⟩
    have hm1 : φ r (.inr (.inl (c, u1))) ∈ Sym2.map (h0MapOf H1 H0 P (φ r') (hdisjU r' hr') e') ed := by
      rw [hed]; simp
    rcases Sym2.mem_map.mp hm1 with ⟨z', _, hz'⟩
    cases z' with
    | inl i =>
      fin_cases i
      · change h0MapOf H1 H0 P (φ r') (hdisjU r' hr') e' (.inl 0) = _ at hz'
        rw [h0MapOf_inl0] at hz'
        by_cases hrr : r' = r
        · subst hrr; cases (φ r').injective hz'
        · exact (hpd r' hr' r hr hrr _ _ hz').elim
      · change h0MapOf H1 H0 P (φ r') (hdisjU r' hr') e' (.inl 1) = _ at hz'
        rw [h0MapOf_inl1] at hz'
        cases he2 : e'.val.2 with
        | inl _ =>
          simp only [he2] at hz'
          by_cases hrr : r' = r
          · subst hrr; cases (φ r').injective hz'
          · exact (hpd r' hr' r hr hrr _ _ hz').elim
        | inr u' =>
          simp only [he2] at hz'
          exact (hdisjU r hr (.inr (.inl (c, u1))) (hz'.symm ▸ P.posH0_in_U e'.val e'.property u' he2)).elim
    | inr w' =>
      rw [h0MapOf_inr] at hz'
      by_cases hrr : r' = r
      · subst hrr; cases (φ r').injective hz'
      · exact (hpd r' hr' r hr hrr _ _ hz').elim

/-- Helper 3: Any walk inside a planted H0-copy (r, e) between its two endpoints has length > v1 + 3*a + 20. -/
private lemma planted_H0_dist_gt {a b n : ℕ} {ι : Type*} [DecidableEq ι]
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (I : Finset ι) (φ : ι → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ I, ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U)
    (hpd : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ z1 z2 : OmegaV H1 H0 P, φ r1 z1 ≠ φ r2 z2)
    {r : ι} (hr : r ∈ I) (e : P.posH0)
    (path : (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)).Walk
      (h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 0))
      (h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1)))
    (hsup : ∀ z ∈ path.support,
      (∃ w : Fin H0.v, z = h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inr w)) ∨
      z = h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 0) ∨
      z = h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1)) :
    H1.v + 3 * a + 20 < path.length := by
  let g0 := h0MapOf H1 H0 P (φ r) (hdisjU r hr) e
  have hno_pq : ¬(mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)).Adj (g0 (.inl 0)) (g0 (.inl 1)) := by
    intro hadj
    rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U I φ hdisjU hadj with
      ⟨hU1, _⟩ | ⟨r', hr', c', hc'⟩ | ⟨r', hr', e', he'⟩
    · exact hdisjU r hr (.inl e.val.1) hU1
    · rcases Finset.mem_image.mp hc' with ⟨ed, hed_m, hed⟩
      have h0m : g0 (.inl 0) ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
      have h1m : g0 (.inl 1) ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
      rcases Sym2.mem_map.mp h0m with ⟨z0, _, hz0⟩
      rcases Sym2.mem_map.mp h1m with ⟨z1, _, hz1⟩
      have hsk0 : r' = r ∧ (∃ x0 : Fin (P.numRoot + P.numChild),
          (x0 = P.parent c' ∨ x0 = P.childIdx c') ∧ x0 = e.val.1) := by
        cases z0 with
        | inl _ =>
          rw [h1MapOf_inl] at hz0
          by_cases hrr : r' = r
          · subst hrr; exact ⟨rfl, P.parent c', Or.inl rfl, Sum.inl.inj ((φ r').injective hz0)⟩
          · exact (hpd r' hr' r hr hrr _ _ hz0).elim
        | inr u =>
          by_cases hs : u = H1.special
          · subst hs; rw [h1MapOf_inr_spec] at hz0
            by_cases hrr : r' = r
            · subst hrr; exact ⟨rfl, P.childIdx c', Or.inr rfl, Sum.inl.inj ((φ r').injective hz0)⟩
            · exact (hpd r' hr' r hr hrr _ _ hz0).elim
          · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hz0
            by_cases hrr : r' = r
            · subst hrr; cases (φ r').injective hz0
            · exact (hpd r' hr' r hr hrr _ _ hz0).elim
      rcases hsk0 with ⟨hr_eq, x0, hx0, hx0_eq⟩
      subst hr_eq
      cases he2 : e.val.2 with
      | inr u =>
        have hg1 : g0 (.inl 1) = u := by
          change (match e.val.2 with | .inl q => φ r' (.inl q) | .inr u => u) = u
          rw [he2]
        rw [hg1] at hz1
        cases z1 with
        | inl _ => rw [h1MapOf_inl] at hz1; exact hdisjU r' hr' _ (hz1 ▸ P.posH0_in_U e.val e.property u he2)
        | inr u1 =>
          by_cases hs : u1 = H1.special
          · subst hs; rw [h1MapOf_inr_spec] at hz1; exact hdisjU r' hr' _ (hz1 ▸ P.posH0_in_U e.val e.property u he2)
          · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hz1; exact hdisjU r' hr' _ (hz1 ▸ P.posH0_in_U e.val e.property u he2)
      | inl q =>
        have hg1 : g0 (.inl 1) = φ r' (.inl q) := by
          change (match e.val.2 with | .inl q => φ r' (.inl q) | .inr u => u) = φ r' (.inl q)
          rw [he2]
        rw [hg1] at hz1
        have hx1 : ∃ x1 : Fin (P.numRoot + P.numChild),
            (x1 = P.parent c' ∨ x1 = P.childIdx c') ∧ x1 = q := by
          cases z1 with
          | inl _ => rw [h1MapOf_inl] at hz1; exact ⟨P.parent c', Or.inl rfl, Sum.inl.inj ((φ r').injective hz1)⟩
          | inr u1 =>
            by_cases hs : u1 = H1.special
            · subst hs; rw [h1MapOf_inr_spec] at hz1; exact ⟨P.childIdx c', Or.inr rfl, Sum.inl.inj ((φ r').injective hz1)⟩
            · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hz1; cases (φ r').injective hz1
        rcases hx1 with ⟨x1, hx1, hx1_eq⟩
        have hne_eq : e.val.1 ≠ q := fun h => P.posH0_ne e.val e.property (by rw [he2, h])
        have hadj_base : P.baseGraph.Adj e.val.1 q := by
          rw [P.baseGraph_adj_iff]
          rw [hx0_eq] at hx0
          rw [hx1_eq] at hx1
          rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
          · exact (hne_eq (h0.trans h1.symm)).elim
          · exact ⟨c', Or.inl ⟨h0, h1⟩⟩
          · exact ⟨c', Or.inr ⟨h1, h0⟩⟩
          · exact (hne_eq (h0.trans h1.symm)).elim
        have hgt := P.girth_gt e.val e.property q he2 (SimpleGraph.Walk.cons hadj_base .nil)
        change 3 * a + 10 < 1 at hgt
        omega
    · rcases Finset.mem_image.mp he' with ⟨ed, hed_m, hed⟩
      have h0m : g0 (.inl 0) ∈ Sym2.map (h0MapOf H1 H0 P (φ r') (hdisjU r' hr') e') ed := by rw [hed]; simp
      have h1m : g0 (.inl 1) ∈ Sym2.map (h0MapOf H1 H0 P (φ r') (hdisjU r' hr') e') ed := by rw [hed]; simp
      rcases Sym2.mem_map.mp h0m with ⟨z0, hz0m, hz0⟩
      rcases Sym2.mem_map.mp h1m with ⟨z1, hz1m, hz1⟩
      have hz0_root : ∃ i : Fin 2, z0 = .inl i := by
        cases z0 with
        | inl i => exact ⟨i, rfl⟩
        | inr w =>
          rw [h0MapOf_inr] at hz0
          by_cases hrr : r' = r
          · subst hrr; cases (φ r').injective hz0
          · exact (hpd r' hr' r hr hrr _ _ hz0).elim
      have hz1_root : ∃ j : Fin 2, z1 = .inl j := by
        cases z1 with
        | inl j => exact ⟨j, rfl⟩
        | inr w =>
          rw [h0MapOf_inr] at hz1
          cases he2 : e.val.2 with
          | inl q =>
            have hg1 : g0 (.inl 1) = φ r (.inl q) := by
              change (match e.val.2 with | .inl q => φ r (.inl q) | .inr u => u) = φ r (.inl q)
              rw [he2]
            rw [hg1] at hz1
            by_cases hrr : r' = r
            · subst hrr; cases (φ r').injective hz1
            · exact (hpd r' hr' r hr hrr _ _ hz1).elim
          | inr u =>
            have hg1 : g0 (.inl 1) = u := by
              change (match e.val.2 with | .inl q => φ r (.inl q) | .inr u => u) = u
              rw [he2]
            rw [hg1] at hz1
            exact (hdisjU r' hr' _ (hz1 ▸ P.posH0_in_U e.val e.property u he2)).elim
      rcases hz0_root with ⟨i, rfl⟩
      rcases hz1_root with ⟨j, rfl⟩
      induction ed using Sym2.ind with
      | _ a1 b1 =>
        have hadj0 : H0.rooted.graph.Adj a1 b1 := H0.rooted.graph.mem_edgeFinset.mp hed_m
        have ha1_eq : (a1 = .inl i ∧ b1 = .inl j) ∨ (a1 = .inl j ∧ b1 = .inl i) := by
          simp only [Sym2.mem_iff] at hz0m hz1m
          have hne_z : (Sum.inl i : Fin 2 ⊕ Fin H0.v) ≠ .inl j := by
            intro h; rw [h] at hz0
            have : g0 (.inl 0) = g0 (.inl 1) := hz0.symm.trans hz1
            cases g0.injective this
          rcases hz0m with h0a | h0b <;> rcases hz1m with h1a | h1b
          · exact (hne_z (h0a.trans h1a.symm)).elim
          · exact Or.inl ⟨h0a.symm, h1b.symm⟩
          · exact Or.inr ⟨h1a.symm, h0b.symm⟩
          · exact (hne_z (h0b.trans h1b.symm)).elim
        rcases ha1_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact H0.rooted.no_root_edge i j hadj0
        · exact H0.rooted.no_root_edge j i hadj0
  have hlift : ∀ {u1 u2 : Fin n}
      (pw : (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)).Walk u1 u2),
      (∀ z ∈ pw.support, (∃ w : Fin H0.v, z = g0 (.inr w)) ∨ z = g0 (.inl 0) ∨ z = g0 (.inl 1)) →
      ∀ (x1 x2 : Fin 2 ⊕ Fin H0.v), g0 x1 = u1 → g0 x2 = u2 →
      ∃ hw : H0.rooted.graph.Walk x1 x2, hw.length = pw.length := by
    intro u1 u2 pw
    induction pw with
    | nil =>
      intro _ x1 x2 hx1 hx2
      have : x1 = x2 := g0.injective (hx1.trans hx2.symm)
      subst this; exact ⟨.nil, rfl⟩
    | @cons u1 u2 u3 hadj pw' ih =>
      intro hsup' x1 x3 hx1 hx3
      have hu2_in := hsup' u2 (List.mem_cons_of_mem _ pw'.start_mem_support)
      have hx2_ex : ∃ x2 : Fin 2 ⊕ Fin H0.v, g0 x2 = u2 := by
        rcases hu2_in with ⟨w2, rfl⟩ | rfl | rfl
        · exact ⟨.inr w2, rfl⟩
        · exact ⟨.inl 0, rfl⟩
        · exact ⟨.inl 1, rfl⟩
      rcases hx2_ex with ⟨x2, hx2⟩
      have hadj0 : H0.rooted.graph.Adj x1 x2 := by
        cases x1 with
        | inr w1 =>
          rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e (hx1 ▸ hadj) with
            ⟨z2, hz2, hz2_eq⟩
          have : z2 = x2 := g0.injective (hz2_eq.trans hx2.symm)
          rwa [← this]
        | inl i =>
          cases x2 with
          | inr w2 =>
            rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e
              (hx2 ▸ (mkGraph _).symm.symm _ _ hadj) with ⟨z1, hz1, hz1_eq⟩
            have : z1 = .inl i := g0.injective (hz1_eq.trans hx1.symm)
            exact H0.rooted.graph.symm.symm _ _ (this ▸ hz1)
          | inl j =>
            fin_cases j <;> fin_cases i
            · change g0 (.inl 0) = u1 at hx1; change g0 (.inl 0) = u2 at hx2
              exact ((mkGraph _).loopless.irrefl _ (by rw [← hx1, ← hx2] at hadj; exact hadj)).elim
            · change g0 (.inl 1) = u1 at hx1; change g0 (.inl 0) = u2 at hx2
              exact (hno_pq ((mkGraph _).symm.symm _ _ (by rw [← hx1, ← hx2] at hadj; exact hadj))).elim
            · change g0 (.inl 0) = u1 at hx1; change g0 (.inl 1) = u2 at hx2
              exact (hno_pq (by rw [← hx1, ← hx2] at hadj; exact hadj)).elim
            · change g0 (.inl 1) = u1 at hx1; change g0 (.inl 1) = u2 at hx2
              exact ((mkGraph _).loopless.irrefl _ (by rw [← hx1, ← hx2] at hadj; exact hadj)).elim
      rcases ih (fun z hz => hsup' z (List.mem_cons_of_mem _ hz)) x2 x3 hx2 hx3 with ⟨hw', hlen⟩
      exact ⟨.cons hadj0 hw', by simp [hlen]⟩
  rcases hlift path hsup (.inl 0) (.inl 1) rfl rfl with ⟨hw, hlen⟩
  rw [← hlen]; exact H0.dist_gt hw

/-- In a simple path in G_base whose endpoints lie outside all planted H0-copy interiors,
if length ≤ v1 + 3*a + 20 then the path cannot visit any planted H0-copy interior. -/
private lemma path_avoids_H0_int_of_short {a b n : ℕ} {ι : Type*} [DecidableEq ι]
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (I : Finset ι) (φ : ι → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ I, ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U)
    (hpd : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ z1 z2 : OmegaV H1 H0 P, φ r1 z1 ≠ φ r2 z2)
    {s t : Fin n} (path : (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)).Walk s t)
    (hpath : path.IsPath)
    (hlen : path.length ≤ H1.v + 3 * a + 20)
    (hs_out : ∀ r' (hr' : r' ∈ I) (e' : P.posH0) (w : Fin H0.v), s ≠ φ r' (.inr (.inr (e', w))))
    (ht_out : ∀ r' (hr' : r' ∈ I) (e' : P.posH0) (w : Fin H0.v), t ≠ φ r' (.inr (.inr (e', w)))) :
    ∀ z ∈ path.support, ∀ r' (hr' : r' ∈ I) (e' : P.posH0) (w : Fin H0.v),
      z ≠ φ r' (.inr (.inr (e', w))) := by
  let G := mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)
  intro z hz r' hr' e' w heq
  let g0 := h0MapOf H1 H0 P (φ r') (hdisjU r' hr') e'
  let Sint : Finset (Fin n) := Finset.univ.image (fun w0 : Fin H0.v => g0 (.inr w0))
  have hzS : z ∈ Sint := heq ▸ Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
  have hsS : s ∉ Sint := fun hm => by rcases Finset.mem_image.mp hm with ⟨w0, _, hw0⟩; exact hs_out r' hr' e' w0 hw0.symm
  have htS : t ∉ Sint := fun hm => by rcases Finset.mem_image.mp hm with ⟨w0, _, hw0⟩; exact ht_out r' hr' e' w0 hw0.symm
  have hsep : ∀ u1 u2 : Fin n, u1 ∈ Sint → u2 ∉ Sint → G.Adj u1 u2 → u2 = g0 (.inl 0) ∨ u2 = g0 (.inl 1) := by
    intro u1 u2 hu1 hu2 hadj
    rcases Finset.mem_image.mp hu1 with ⟨w1, _, rfl⟩
    rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr' e' hadj with ⟨z2, _, hz2⟩
    cases z2 with
    | inl i => fin_cases i; exact Or.inl hz2.symm; exact Or.inr hz2.symm
    | inr w2 => exact (hu2 (Finset.mem_image.mpr ⟨w2, Finset.mem_univ _, hz2⟩)).elim
  have hfirst_exit : ∀ {u1 u2 : Fin n} (pw : G.Walk u1 u2), pw.IsPath → u1 ∈ Sint → u2 ∉ Sint →
      ∃ (e : Fin n) (seg : G.Walk u1 e),
        (e = g0 (.inl 0) ∨ e = g0 (.inl 1)) ∧
        (∀ u ∈ seg.support, u ∈ Sint ∨ u = e) ∧
        seg.length ≤ pw.length ∧
        e ∈ pw.support := by
    intro u1 u2 pw
    induction pw with
    | nil => intro _ h1 h2; exact (h2 h1).elim
    | @cons a1 a2 a3 hadj pw' ih =>
      intro hp h1 h3
      by_cases h2 : a2 ∈ Sint
      · rcases ih (hp.of_cons) h2 h3 with ⟨e, seg, he, hsup, hle, hm⟩
        exact ⟨e, .cons hadj seg, he, fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Or.inl h1
          · exact hsup u hu', by simp; omega, List.mem_cons_of_mem _ hm⟩
      · exact ⟨a2, .cons hadj .nil, hsep a1 a2 h1 h2 hadj, fun u hu => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl; exact Or.inl h1; exact Or.inr rfl,
          by simp, List.mem_cons_of_mem _ pw'.start_mem_support⟩
  let pL := path.takeUntil z hz
  let pR := path.dropUntil z hz
  have hsplit_len : pL.length + pR.length = path.length := by
    have h := congrArg SimpleGraph.Walk.length (path.take_spec hz)
    rw [SimpleGraph.Walk.length_append] at h
    exact h
  have hsplit_nd : (pL.support.dropLast).Disjoint pR.support := by
    have hnd : path.support.Nodup := hpath.support_nodup
    have hsp : path.support = pL.support ++ pR.support.tail := by
      have h := congrArg SimpleGraph.Walk.support (path.take_spec hz)
      rw [SimpleGraph.Walk.support_append] at h
      exact h.symm
    intro u huL huR
    rw [hsp] at hnd
    have hnd_app := List.nodup_append.mp hnd
    by_cases huz : u = z
    · subst huz
      have hL_end : pL.support = pL.support.dropLast ++ [u] := by
        have hne : pL.support ≠ [] := SimpleGraph.Walk.support_ne_nil pL
        have hlast : pL.support.getLast hne = u := SimpleGraph.Walk.getLast_support pL
        simpa [hlast] using (List.dropLast_append_getLast hne).symm
      rw [hL_end] at hnd_app
      exact (List.nodup_append.mp hnd_app.1).2.2 u huL u (List.mem_singleton_self u) rfl
    · have huR_tail : u ∈ pR.support.tail := by
        have hne : pR.support ≠ [] := SimpleGraph.Walk.support_ne_nil pR
        cases hs : pR.support with
        | nil => exact (hne hs).elim
        | cons hd tl =>
          have : hd = z := by
            have h1 := SimpleGraph.Walk.support_eq_cons pR
            rw [hs] at h1; exact (List.cons.inj h1).1
          subst this
          rw [hs] at huR
          exact (List.mem_cons.mp huR).resolve_left huz
      exact hnd_app.2.2 u (List.dropLast_subset _ huL) u huR_tail rfl
  have hpath_app : (pL.append pR).IsPath := by rwa [path.take_spec hz]
  rcases hfirst_exit pL.reverse (hpath_app.of_append_left.reverse) hzS hsS with
    ⟨e1, seg1, he1, hsup1, hle1, hm1⟩
  rcases hfirst_exit pR hpath_app.of_append_right hzS htS with
    ⟨e2, seg2, he2, hsup2, hle2, hm2⟩
  have hne_e : e1 ≠ e2 := by
    intro heq_e
    have hm1' : e1 ∈ pL.support := by simpa [SimpleGraph.Walk.support_reverse] using hm1
    have hnot_z : e1 ≠ z := fun h => by
      have : z ∉ Sint := by
        rw [← h]; rcases he1 with h1 | h1 <;> rw [h1] <;>
          intro hm <;> rcases Finset.mem_image.mp hm with ⟨_, _, hw0⟩ <;> cases g0.injective hw0
      exact this hzS
    have hm1_dl : e1 ∈ pL.support.dropLast := by
      have hne : pL.support ≠ [] := SimpleGraph.Walk.support_ne_nil pL
      have hlast : pL.support.getLast hne = z := SimpleGraph.Walk.getLast_support pL
      have h := (List.dropLast_append_getLast hne).symm
      rw [hlast] at h; rw [h] at hm1'
      exact (List.mem_append.mp hm1').resolve_right (by simpa using hnot_z)
    exact hsplit_nd hm1_dl (heq_e ▸ hm2)
  have hex_raw : ∃ raw : G.Walk (g0 (.inl 0)) (g0 (.inl 1)),
      raw.length ≤ path.length ∧
      ∀ u ∈ raw.support,
        (∃ w0 : Fin H0.v, u = g0 (.inr w0)) ∨ u = g0 (.inl 0) ∨ u = g0 (.inl 1) := by
    have hsum : seg1.length + seg2.length ≤ path.length := by
      have := pL.length_reverse
      omega
    rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne_e
    · refine ⟨(seg1.reverse.append seg2).copy h1 h2, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_reverse]; exact hsum
      · intro u hu
        simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append,
          SimpleGraph.Walk.support_reverse] at hu
        rcases List.mem_append.mp hu with hL | hR
        · rw [List.mem_reverse] at hL
          rcases hsup1 u hL with hS | hE
          · rcases Finset.mem_image.mp hS with ⟨w0, _, hw0⟩; exact Or.inl ⟨w0, hw0.symm⟩
          · exact Or.inr (Or.inl (hE.trans h1))
        · rcases hsup2 u (List.mem_of_mem_tail hR) with hS | hE
          · rcases Finset.mem_image.mp hS with ⟨w0, _, hw0⟩; exact Or.inl ⟨w0, hw0.symm⟩
          · exact Or.inr (Or.inr (hE.trans h2))
    · refine ⟨(seg2.reverse.append seg1).copy h2 h1, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_reverse]; omega
      · intro u hu
        simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append,
          SimpleGraph.Walk.support_reverse] at hu
        rcases List.mem_append.mp hu with hL | hR
        · rw [List.mem_reverse] at hL
          rcases hsup2 u hL with hS | hE
          · rcases Finset.mem_image.mp hS with ⟨w0, _, hw0⟩; exact Or.inl ⟨w0, hw0.symm⟩
          · exact Or.inr (Or.inl (hE.trans h2))
        · rcases hsup1 u (List.mem_of_mem_tail hR) with hS | hE
          · rcases Finset.mem_image.mp hS with ⟨w0, _, hw0⟩; exact Or.inl ⟨w0, hw0.symm⟩
          · exact Or.inr (Or.inr (hE.trans h1))
    · exact absurd (h1.trans h2.symm) hne_e
  rcases hex_raw with ⟨raw, hraw_len, hraw_sup⟩
  have hgt := planted_H0_dist_gt H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr' e' raw hraw_sup
  omega

/-- Shared helper: any 2-connected graph H (with |V| ≥ 3) embedded into G_base that avoids all
H0-interiors and touches a vertex of block r0 must lie completely inside a single planted H1-copy
of block r0. -/
private lemma two_conn_in_single_H1 {a b n : ℕ} {ι : Type*} [DecidableEq ι]
    {V : Type*} [Fintype V] [DecidableEq V]
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (I : Finset ι) (φ : ι → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ I, ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U)
    (hpd : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ z1 z2 : OmegaV H1 H0 P, φ r1 z1 ≠ φ r2 z2)
    (H : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (h2conn : ∀ x : V, (H.induce {z | z ≠ x}).Connected)
    (r0 : ι) (hr0 : r0 ∈ I)
    (f : V ↪ Fin n)
    (hf : ∀ x y : V, H.Adj x y → (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)).Adj (f x) (f y))
    (hno_H0 : ∀ (r : ι) (hr : r ∈ I) (e : P.posH0) (z : V) (w : Fin H0.v),
      f z ≠ φ r (.inr (.inr (e, w))))
    (z0 : V) (hz0 : ∃ x0 : OmegaV H1 H0 P, f z0 = φ r0 x0 ∧ ∀ e w, x0 ≠ .inr (.inr (e, w))) :
    ∃ c : Fin P.numChild, ∀ z : V, f z ∈ Set.range (h1MapOf H1 H0 P (φ r0) c) := by
  classical
  let G := mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)
  have hreach_z0 : ∀ z : V, H.Reachable z0 z := by
    intro z
    by_cases hz : z = z0
    · subst hz; exact SimpleGraph.Reachable.refl _
    · have hlt : ({z0, z} : Finset V).card < (Finset.univ : Finset V).card := by
        calc ({z0, z} : Finset V).card ≤ 2 := Finset.card_le_two
          _ < Fintype.card V := hcard
      obtain ⟨w0, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact ⟨(Classical.choice ((h2conn w0).preconnected ⟨z0, fun h => hm.1 h.symm⟩ ⟨z, fun h => hm.2 h.symm⟩)).map
        (⟨Subtype.val, fun h => h⟩ : H.induce {u | u ≠ w0} →g H)⟩
  have hin_r0 : ∀ z : V, ∃ x : OmegaV H1 H0 P, f z = φ r0 x ∧ ∀ e w, x ≠ .inr (.inr (e, w)) := by
    have hstep : ∀ {z1 z2 : V} (pw : H.Walk z1 z2),
        (∃ x : OmegaV H1 H0 P, f z1 = φ r0 x ∧ ∀ e w, x ≠ .inr (.inr (e, w))) →
        ∃ x : OmegaV H1 H0 P, f z2 = φ r0 x ∧ ∀ e w, x ≠ .inr (.inr (e, w)) := by
      intro z1 z2 pw
      induction pw with
      | nil => exact id
      | @cons s1 s2 _ hadj _ ih =>
        intro ⟨x1, hx1, hx1_not⟩
        apply ih
        rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U I φ hdisjU (hf s1 s2 hadj) with
          ⟨hU1, _⟩ | ⟨r', hr', c', hc'⟩ | ⟨r', hr', e', he'⟩
        · exact (hdisjU r0 hr0 x1 (hx1 ▸ hU1)).elim
        · rcases Finset.mem_image.mp hc' with ⟨ed, _, hed⟩
          have hm1 : f s1 ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
          have hm2 : f s2 ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
          rcases Sym2.mem_map.mp hm1 with ⟨za, _, hza⟩
          rcases Sym2.mem_map.mp hm2 with ⟨zb, _, hzb⟩
          have hrr : r' = r0 := by
            by_contra hne
            cases za with
            | inl _ => rw [h1MapOf_inl] at hza; exact hpd r' hr' r0 hr0 hne _ _ (hza.trans hx1)
            | inr u =>
              by_cases hs : u = H1.special
              · subst hs; rw [h1MapOf_inr_spec] at hza; exact hpd r' hr' r0 hr0 hne _ _ (hza.trans hx1)
              · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hza; exact hpd r' hr' r0 hr0 hne _ _ (hza.trans hx1)
          subst hrr
          cases zb with
          | inl _ =>
            rw [h1MapOf_inl] at hzb
            exact ⟨.inl (P.parent c'), hzb.symm, fun e w h => by cases h⟩
          | inr u =>
            by_cases hs : u = H1.special
            · subst hs; rw [h1MapOf_inr_spec] at hzb
              exact ⟨.inl (P.childIdx c'), hzb.symm, fun e w h => by cases h⟩
            · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hzb
              exact ⟨.inr (.inl (c', ⟨u, hs⟩)), hzb.symm, fun e w h => by cases h⟩
        · rcases Finset.mem_image.mp he' with ⟨ed, hed_m, hed⟩
          induction ed using Sym2.ind with
          | _ a1 b1 =>
            cases a1 with
            | inr w =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hed
              rcases hed with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact (hno_H0 r' hr' e' s1 w h1.symm).elim
              · exact (hno_H0 r' hr' e' s2 w h2.symm).elim
            | inl _ =>
              cases b1 with
              | inr w =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hed
                rcases hed with ⟨_, h2⟩ | ⟨_, h1⟩
                · exact (hno_H0 r' hr' e' s2 w h2.symm).elim
                · exact (hno_H0 r' hr' e' s1 w h1.symm).elim
              | inl _ => exact (H0.rooted.no_root_edge _ _ (H0.rooted.graph.mem_edgeFinset.mp hed_m)).elim
    exact fun z => let ⟨pw⟩ := hreach_z0 z; hstep pw hz0
  have hchild_inj : ∀ c1 c2 : Fin P.numChild, P.childIdx c1 = P.childIdx c2 → c1 = c2 := by
    intro c1 c2 h
    have hv := congrArg Fin.val h
    change P.numRoot + c1.val = P.numRoot + c2.val at hv
    exact Fin.ext (by omega)
  let Gf : SimpleGraph (Fin n) :=
    { Adj := fun u w => G.Adj u w ∧ u ∈ Set.range f ∧ w ∈ Set.range f
      symm := ⟨fun _ _ ⟨h, h1, h2⟩ => ⟨G.symm.symm _ _ h, h2, h1⟩⟩
      loopless := ⟨fun u ⟨h, _, _⟩ => G.loopless.irrefl u h⟩ }
  have hff : ∀ x y : V, H.Adj x y → Gf.Adj (f x) (f y) :=
    fun x y hadj => ⟨hf x y hadj, ⟨x, rfl⟩, ⟨y, rfl⟩⟩
  have hdown : ∀ d : ℕ, d ≤ P.numChild →
      (∃ c : Fin P.numChild, P.numChild - d ≤ c.val ∧
        ∀ z : V, f z ∈ Set.range (h1MapOf H1 H0 P (φ r0) c)) ∨
      (∀ z : V, ∀ c : Fin P.numChild, P.numChild - d ≤ c.val →
        f z ≠ φ r0 (.inl (P.childIdx c)) ∧ ∀ u : H1NonSpec H1, f z ≠ φ r0 (.inr (.inl (c, u)))) := by
    intro d
    induction d with
    | zero =>
      intro _; right; intro z c hc; have := c.isLt; omega
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨c, hcl, hcrg⟩ | havoid
      · exact Or.inl ⟨c, by omega, hcrg⟩
      · let ck : Fin P.numChild := ⟨P.numChild - 1 - d, by omega⟩
        let Sk : Set (Fin n) := {u | u = φ r0 (.inl (P.childIdx ck)) ∨
          ∃ w : H1NonSpec H1, u = φ r0 (.inr (.inl (ck, w)))}
        have hsep : ∀ u1 u2 : Fin n, u1 ∈ Sk → u2 ∉ Sk → Gf.Adj u1 u2 →
            u1 = φ r0 (.inl (P.parent ck)) ∨ u2 = φ r0 (.inl (P.parent ck)) := by
          intro u1 u2 hu1 hu2 ⟨hadj, _, hrg2⟩
          rcases hrg2 with ⟨z2, rfl⟩
          rcases hu1 with rfl | ⟨w1, rfl⟩
          · rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U I φ hdisjU hadj with
              ⟨hU1, _⟩ | ⟨r', hr', c', hc'⟩ | ⟨r', hr', e', he'⟩
            · exact (hdisjU r0 hr0 _ hU1).elim
            · rcases Finset.mem_image.mp hc' with ⟨ed, _, hed⟩
              have hm1 : φ r0 (.inl (P.childIdx ck)) ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by
                rw [hed]; simp
              have hm2 : f z2 ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
              rcases Sym2.mem_map.mp hm1 with ⟨za, _, hza⟩
              rcases Sym2.mem_map.mp hm2 with ⟨zb, _, hzb⟩
              have hrr : r' = r0 := by
                by_contra hne
                cases za with
                | inl _ => rw [h1MapOf_inl] at hza; exact hpd r' hr' r0 hr0 hne _ _ hza
                | inr u =>
                  by_cases hs : u = H1.special
                  · subst hs; rw [h1MapOf_inr_spec] at hza; exact hpd r' hr' r0 hr0 hne _ _ hza
                  · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hza; exact hpd r' hr' r0 hr0 hne _ _ hza
              subst hrr
              have hc'_eq : c' = ck := by
                cases za with
                | inl _ =>
                  rw [h1MapOf_inl] at hza
                  have hpar_eq : P.parent c' = P.childIdx ck := Sum.inl.inj ((φ r').injective hza)
                  have hlt := P.parent_lt c'
                  have hval : (P.parent c').val = P.numRoot + ck.val := congrArg Fin.val hpar_eq
                  have hge : P.numChild - d ≤ c'.val := by
                    have hck : ck.val = P.numChild - 1 - d := rfl
                    omega
                  exfalso
                  cases zb with
                  | inl _ =>
                    rw [h1MapOf_inl] at hzb
                    -- f z2 = φ r0 (.inl (P.parent c')) = φ r0 (.inl (P.childIdx ck)) ∈ Sk!
                    exact hu2 (Or.inl (hzb.symm.trans (by rw [hpar_eq])))
                  | inr u =>
                    by_cases hs : u = H1.special
                    · subst hs; rw [h1MapOf_inr_spec] at hzb
                      exact (havoid z2 c' hge).1 hzb.symm
                    · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hzb
                      exact (havoid z2 c' hge).2 ⟨u, hs⟩ hzb.symm
                | inr u =>
                  by_cases hs : u = H1.special
                  · subst hs; rw [h1MapOf_inr_spec] at hza
                    exact hchild_inj c' ck (Sum.inl.inj ((φ r').injective hza))
                  · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hza
                    cases (φ r').injective hza
              subst hc'_eq
              cases zb with
              | inl _ => rw [h1MapOf_inl] at hzb; exact Or.inr hzb.symm
              | inr u =>
                by_cases hs : u = H1.special
                · subst hs; rw [h1MapOf_inr_spec] at hzb; exact (hu2 (Or.inl hzb.symm)).elim
                · rw [h1MapOf_inr_ne H1 H0 P (φ r') ck hs] at hzb
                  exact (hu2 (Or.inr ⟨⟨u, hs⟩, hzb.symm⟩)).elim
            · rcases Finset.mem_image.mp he' with ⟨ed, hed_m, hed⟩
              induction ed using Sym2.ind with
              | _ a1 b1 =>
                cases a1 with
                | inr w =>
                  simp only [Sym2.map_mk, Sym2.eq_iff] at hed
                  rcases hed with ⟨h1, _⟩ | ⟨h2, _⟩
                  · by_cases hrr : r' = r0
                    · subst hrr; cases (φ r').injective h1
                    · exact (hpd r' hr' r0 hr0 hrr _ _ h1).elim
                  · exact (hno_H0 r' hr' e' z2 w h2.symm).elim
                | inl _ =>
                  cases b1 with
                  | inr w =>
                    simp only [Sym2.map_mk, Sym2.eq_iff] at hed
                    rcases hed with ⟨_, h2⟩ | ⟨_, h1⟩
                    · exact (hno_H0 r' hr' e' z2 w h2.symm).elim
                    · by_cases hrr : r' = r0
                      · subst hrr; cases (φ r').injective h1
                      · exact (hpd r' hr' r0 hr0 hrr _ _ h1).elim
                  | inl _ => exact (H0.rooted.no_root_edge _ _ (H0.rooted.graph.mem_edgeFinset.mp hed_m)).elim
          · rcases planted_H1_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr0 ck hadj with
              ⟨zb, _, hzb⟩
            cases zb with
            | inl _ => rw [h1MapOf_inl] at hzb; exact Or.inr hzb.symm
            | inr u =>
              by_cases hs : u = H1.special
              · subst hs; rw [h1MapOf_inr_spec] at hzb; exact (hu2 (Or.inl hzb.symm)).elim
              · rw [h1MapOf_inr_ne H1 H0 P (φ r0) ck hs] at hzb
                exact (hu2 (Or.inr ⟨⟨u, hs⟩, hzb.symm⟩)).elim
        rcases two_conn_block_cut H Gf hcard h2conn f hff Sk (φ r0 (.inl (P.parent ck))) hsep with
          hIn | hOut
        · left; refine ⟨ck, by change P.numChild - (d + 1) ≤ P.numChild - 1 - d; omega, fun z => ?_⟩
          rcases hIn z with hz | hz
          · rcases hz with hz | ⟨w, hz⟩
            · exact ⟨.inr H1.special, (h1MapOf_inr_spec H1 H0 P (φ r0) ck).trans hz.symm⟩
            · exact ⟨.inr w.val, (h1MapOf_inr_ne H1 H0 P (φ r0) ck w.property).trans hz.symm⟩
          · exact ⟨.inl 0, (h1MapOf_inl H1 H0 P (φ r0) ck 0).trans hz.symm⟩
        · right; intro z c hc
          by_cases heq_k : c = ck
          · subst heq_k
            have hne_par : φ r0 (.inl (P.parent ck)) ∉ Sk := by
              intro hm; rcases hm with h | ⟨_, h⟩
              · have hv : (P.parent ck).val = P.numRoot + ck.val :=
                  congrArg Fin.val (Sum.inl.inj ((φ r0).injective h))
                have := P.parent_lt ck; omega
              · cases (φ r0).injective h
            refine ⟨fun hz => ?_, fun u hz => ?_⟩
            · rcases hOut z with h1 | h2
              · exact h1 (Or.inl hz)
              · exact hne_par (h2 ▸ Or.inl hz)
            · rcases hOut z with h1 | h2
              · exact h1 (Or.inr ⟨u, hz⟩)
              · exact hne_par (h2 ▸ Or.inr ⟨u, hz⟩)
          · have hge : P.numChild - d ≤ c.val := by
              have hne_v : c.val ≠ ck.val := fun h => heq_k (Fin.ext h)
              change c.val ≠ P.numChild - 1 - d at hne_v
              omega
            exact havoid z c hge
  rcases hdown P.numChild le_rfl with ⟨c, _, hc⟩ | havoid_all
  · exact ⟨c, hc⟩
  · exfalso
    -- Every f z must be in P.numRoot, which is an independent set in G!
    have hlt_root : ∃ w0 : V, w0 ≠ z0 := by
      have h1 : ({z0} : Finset V).card < (Finset.univ : Finset V).card := by
        calc ({z0} : Finset V).card = 1 := Finset.card_singleton z0
          _ < Fintype.card V := by omega
      obtain ⟨w0, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
      exact ⟨w0, by simpa using hm⟩
    rcases hlt_root with ⟨w0, hw0⟩
    have hne_z1 : ∃ z1 : V, H.Adj z0 z1 := by
      have hlt2 : ({z0, w0} : Finset V).card < (Finset.univ : Finset V).card := by
        calc ({z0, w0} : Finset V).card ≤ 2 := Finset.card_le_two
          _ < Fintype.card V := hcard
      obtain ⟨w1, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      obtain ⟨pw⟩ := (h2conn w1).preconnected ⟨z0, fun h => hm.1 h.symm⟩ ⟨w0, fun h => hm.2 h.symm⟩
      cases pw with
      | nil => exact (hw0 rfl).elim
      | @cons _ s2 _ hadj _ => exact ⟨s2.val, hadj⟩
    rcases hne_z1 with ⟨z1, hadj⟩
    have hroot_only : ∀ z : V, ∃ x : Fin (P.numRoot + P.numChild),
        f z = φ r0 (.inl x) ∧ x.val < P.numRoot := by
      intro z
      rcases hin_r0 z with ⟨x, hx, hxn⟩
      cases x with
      | inl i =>
        refine ⟨i, hx, ?_⟩
        by_contra hge; push Not at hge
        let c : Fin P.numChild := ⟨i.val - P.numRoot, by have := i.isLt; omega⟩
        have hci : P.childIdx c = i := Fin.ext (by change P.numRoot + (i.val - P.numRoot) = i.val; omega)
        exact (havoid_all z c (by omega)).1 (by rw [hci, hx])
      | inr y =>
        cases y with
        | inl p => exact ((havoid_all z p.1 (by omega)).2 p.2 hx).elim
        | inr p => exact (hxn p.1 p.2 rfl).elim
    rcases hroot_only z0 with ⟨x1, hx1, hx1_lt⟩
    rcases hroot_only z1 with ⟨x2, hx2, hx2_lt⟩
    rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U I φ hdisjU (hf z0 z1 hadj) with
      ⟨hU1, _⟩ | ⟨r', hr', c', hc'⟩ | ⟨r', hr', e', he'⟩
    · exact hdisjU r0 hr0 (.inl x1) (hx1 ▸ hU1)
    · rcases Finset.mem_image.mp hc' with ⟨ed, hed_m, hed⟩
      induction ed using Sym2.ind with
      | _ a1 b1 =>
        have hadj1 := H1.rooted.graph.mem_edgeFinset.mp hed_m
        have hnot_both_root : ∀ z : Fin 1 ⊕ Fin H1.v,
            (∃ i : Fin (P.numRoot + P.numChild), h1MapOf H1 H0 P (φ r') c' z = φ r0 (.inl i) ∧ i.val < P.numRoot) →
            ∃ j : Fin 1, z = .inl j := by
          intro z ⟨i, hz, hilt⟩
          cases z with
          | inl j => exact ⟨j, rfl⟩
          | inr u =>
            by_cases hs : u = H1.special
            · subst hs; rw [h1MapOf_inr_spec] at hz
              by_cases hrr : r' = r0
              · subst hrr
                have heq := Sum.inl.inj ((φ r').injective hz)
                have hv : P.numRoot + c'.val = i.val := congrArg Fin.val heq
                omega
              · exact (hpd r' hr' r0 hr0 hrr _ _ hz).elim
            · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hz
              by_cases hrr : r' = r0
              · subst hrr; cases (φ r').injective hz
              · exact (hpd r' hr' r0 hr0 hrr _ _ hz).elim
        simp only [Sym2.map_mk, Sym2.eq_iff] at hed
        rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hnot_both_root a1 ⟨x1, h1.trans hx1, hx1_lt⟩ with ⟨j1, rfl⟩
          rcases hnot_both_root b1 ⟨x2, h2.trans hx2, hx2_lt⟩ with ⟨j2, rfl⟩
          exact H1.rooted.no_root_edge j1 j2 hadj1
        · rcases hnot_both_root b1 ⟨x1, h2.trans hx1, hx1_lt⟩ with ⟨j1, rfl⟩
          rcases hnot_both_root a1 ⟨x2, h1.trans hx2, hx2_lt⟩ with ⟨j2, rfl⟩
          exact H1.rooted.no_root_edge j2 j1 hadj1
    · rcases Finset.mem_image.mp he' with ⟨ed, hed_m, hed⟩
      induction ed using Sym2.ind with
      | _ a1 b1 =>
        cases a1 with
        | inr w =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hed
          rcases hed with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hno_H0 r' hr' e' z0 w h1.symm
          · exact hno_H0 r' hr' e' z1 w h2.symm
        | inl _ =>
          cases b1 with
          | inr w =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hed
            rcases hed with ⟨_, h2⟩ | ⟨_, h1⟩
            · exact hno_H0 r' hr' e' z1 w h2.symm
            · exact hno_H0 r' hr' e' z0 w h1.symm
          | inl _ => exact H0.rooted.no_root_edge _ _ (H0.rooted.graph.mem_edgeFinset.mp hed_m)

/-- Shared helper: any walk in G_base avoiding all H0-interiors starting at φ r0 (.inl x1)
and ending at φ r0 (.inl x2) has length > 3*a + 10 whenever (x1, .inl x2) ∈ P.posH0. -/
private lemma planted_H0_no_short_bypass {a b n : ℕ} {ι : Type*} [DecidableEq ι]
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (I : Finset ι) (φ : ι → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ I, ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U)
    (hpd : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ z1 z2 : OmegaV H1 H0 P, φ r1 z1 ≠ φ r2 z2)
    {r : ι} (hr : r ∈ I) (e : P.posH0)
    (path : (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)).Walk
      (h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 0))
      (h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1)))
    (havoid : ∀ z ∈ path.support, ∀ (r' : ι) (hr' : r' ∈ I) (e' : P.posH0) (w : Fin H0.v),
      z ≠ φ r' (.inr (.inr (e', w)))) :
    3 * a + 10 < path.length := by
  classical
  let G := mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)
  let inBlock : Fin n → Prop := fun u =>
    (∃ x : Fin (P.numRoot + P.numChild), u = φ r (.inl x)) ∨
    (∃ (c : Fin P.numChild) (w : H1NonSpec H1), u = φ r (.inr (.inl (c, w))))
  have hno_H0_edge : ∀ u1 u2 : Fin n, G.Adj u1 u2 →
      u1 ∈ path.support → u2 ∈ path.support →
      (u1 ∈ P.U ∧ u2 ∈ P.U) ∨
      (∃ r' ∈ I, ∃ c' : Fin P.numChild,
        s(u1, u2) ∈ rootedCopyEdges H1.rooted (h1MapOf H1 H0 P (φ r') c')) := by
    intro u1 u2 hadj hm1 hm2
    rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U I φ hdisjU hadj with hU | h1 | ⟨r', hr', e', he'⟩
    · exact Or.inl hU
    · exact Or.inr h1
    · exfalso
      rcases Finset.mem_image.mp he' with ⟨ed, hed_m, hed⟩
      induction ed using Sym2.ind with
      | _ a1 b1 =>
        cases a1 with
        | inr w =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hed
          rcases hed with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact havoid u1 hm1 r' hr' e' w h1.symm
          · exact havoid u2 hm2 r' hr' e' w h2.symm
        | inl _ =>
          cases b1 with
          | inr w =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hed
            rcases hed with ⟨_, h2⟩ | ⟨_, h1⟩
            · exact havoid u2 hm2 r' hr' e' w h2.symm
            · exact havoid u1 hm1 r' hr' e' w h1.symm
          | inl _ => exact H0.rooted.no_root_edge _ _ (H0.rooted.graph.mem_edgeFinset.mp hed_m)
  have hstay : ∀ {u1 u2 : Fin n} (pw : G.Walk u1 u2),
      (∀ z ∈ pw.support, ∀ (r' : ι) (hr' : r' ∈ I) (e' : P.posH0) (w : Fin H0.v),
        z ≠ φ r' (.inr (.inr (e', w)))) →
      inBlock u1 → inBlock u2 := by
    intro u1 u2 pw
    induction pw with
    | nil => intro _ h; exact h
    | @cons s1 s2 _ hadj pw' ih =>
      intro hav h1
      apply ih (fun z hz => hav z (List.mem_cons_of_mem _ hz))
      have h1_notU : s1 ∉ P.U := by
        rcases h1 with ⟨x, rfl⟩ | ⟨c, w, rfl⟩ <;> exact hdisjU r hr _
      rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U I φ hdisjU hadj with
        ⟨hU1, _⟩ | ⟨r', hr', c', hc'⟩ | ⟨r', hr', e', he'⟩
      · exact (h1_notU hU1).elim
      · rcases Finset.mem_image.mp hc' with ⟨ed, _, hed⟩
        have hm1 : s1 ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
        have hm2 : s2 ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
        rcases Sym2.mem_map.mp hm1 with ⟨za, _, hza⟩
        rcases Sym2.mem_map.mp hm2 with ⟨zb, _, hzb⟩
        have hrr : r' = r := by
          by_contra hne
          have hmatch : ∃ x : OmegaV H1 H0 P, s1 = φ r x := by
            rcases h1 with ⟨x, hx⟩ | ⟨c, w, hx⟩
            · exact ⟨.inl x, hx⟩
            · exact ⟨.inr (.inl (c, w)), hx⟩
          rcases hmatch with ⟨xr, hxr⟩
          cases za with
          | inl _ => rw [h1MapOf_inl] at hza; exact hpd r' hr' r hr hne _ _ (hza.trans hxr)
          | inr u =>
            by_cases hs : u = H1.special
            · subst hs; rw [h1MapOf_inr_spec] at hza; exact hpd r' hr' r hr hne _ _ (hza.trans hxr)
            · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hza; exact hpd r' hr' r hr hne _ _ (hza.trans hxr)
        subst hrr
        cases zb with
        | inl _ => rw [h1MapOf_inl] at hzb; exact Or.inl ⟨P.parent c', hzb.symm⟩
        | inr u =>
          by_cases hs : u = H1.special
          · subst hs; rw [h1MapOf_inr_spec] at hzb; exact Or.inl ⟨P.childIdx c', hzb.symm⟩
          · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hzb; exact Or.inr ⟨c', ⟨u, hs⟩, hzb.symm⟩
      · exfalso
        rcases Finset.mem_image.mp he' with ⟨ed, hed_m, hed⟩
        induction ed using Sym2.ind with
        | _ a1 b1 =>
          cases a1 with
          | inr w =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hed
            rcases hed with ⟨h1', _⟩ | ⟨h2', _⟩
            · exact hav s1 List.mem_cons_self r' hr' e' w h1'.symm
            · exact hav s2 (List.mem_cons_of_mem _ pw'.start_mem_support) r' hr' e' w h2'.symm
          | inl _ =>
            cases b1 with
            | inr w =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hed
              rcases hed with ⟨_, h2'⟩ | ⟨_, h1'⟩
              · exact hav s2 (List.mem_cons_of_mem _ pw'.start_mem_support) r' hr' e' w h2'.symm
              · exact hav s1 List.mem_cons_self r' hr' e' w h1'.symm
            | inl _ => exact H0.rooted.no_root_edge _ _ (H0.rooted.graph.mem_edgeFinset.mp hed_m)
  have hstart_in : inBlock (h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 0)) :=
    Or.inl ⟨e.val.1, h0MapOf_inl0 _ _ _ _ _ _⟩
  have hend_in : inBlock (h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1)) :=
    hstay path havoid hstart_in
  cases he2 : e.val.2 with
  | inr u =>
    have hq_eq : h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1) = u := by
      rw [h0MapOf_inl1, he2]
    rw [hq_eq] at hend_in
    exfalso
    rcases hend_in with ⟨x, hx⟩ | ⟨c, w, hx⟩ <;>
      exact hdisjU r hr _ (hx.symm ▸ P.posH0_in_U e.val e.property u he2)
  | inl q =>
    let proj : Fin n → Fin (P.numRoot + P.numChild) := fun u =>
      if h : ∃ x : Fin (P.numRoot + P.numChild), u = φ r (.inl x) then Classical.choose h
      else if h2 : ∃ (c : Fin P.numChild) (w : H1NonSpec H1), u = φ r (.inr (.inl (c, w)))
        then P.parent (Classical.choose h2)
      else e.val.1
    have hproj_inl : ∀ x : Fin (P.numRoot + P.numChild), proj (φ r (.inl x)) = x := by
      intro x; simp only [proj]
      have hx : ∃ y, φ r (.inl x) = φ r (.inl y) := ⟨x, rfl⟩
      rw [dif_pos hx]
      exact Sum.inl.inj ((φ r).injective (Classical.choose_spec hx).symm)
    have hproj_ns : ∀ (c : Fin P.numChild) (w : H1NonSpec H1),
        proj (φ r (.inr (.inl (c, w)))) = P.parent c := by
      intro c w; simp only [proj]
      have h1 : ¬∃ x : Fin (P.numRoot + P.numChild), φ r (.inr (.inl (c, w))) = φ r (.inl x) := by
        rintro ⟨x, hx⟩; cases (φ r).injective hx
      have h2 : ∃ (c' : Fin P.numChild) (w' : H1NonSpec H1),
          φ r (.inr (.inl (c, w))) = φ r (.inr (.inl (c', w'))) := ⟨c, w, rfl⟩
      rw [dif_neg h1, dif_pos h2]
      rcases Classical.choose_spec h2 with ⟨w', hw'⟩
      have hc : Classical.choose h2 = c :=
        (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj ((φ r).injective hw')))).1.symm
      rw [hc]
    have hproj_step : ∀ {u1 u2 : Fin n}, G.Adj u1 u2 → inBlock u1 → inBlock u2 →
        (∀ r' (_ : r' ∈ I) (e' : P.posH0) (w : Fin H0.v), u1 ≠ φ r' (.inr (.inr (e', w)))) →
        (∀ r' (_ : r' ∈ I) (e' : P.posH0) (w : Fin H0.v), u2 ≠ φ r' (.inr (.inr (e', w)))) →
        proj u1 = proj u2 ∨ P.baseGraph.Adj (proj u1) (proj u2) := by
      intro u1 u2 hadj hi1 hi2 hav1 hav2
      have h1_notU : u1 ∉ P.U := by rcases hi1 with ⟨x, rfl⟩ | ⟨c, w, rfl⟩ <;> exact hdisjU r hr _
      rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U I φ hdisjU hadj with
        ⟨hU1, _⟩ | ⟨r', hr', c', hc'⟩ | ⟨r', hr', e', he'⟩
      · exact (h1_notU hU1).elim
      · rcases Finset.mem_image.mp hc' with ⟨ed, _, hed⟩
        have hm1 : u1 ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
        have hm2 : u2 ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
        rcases Sym2.mem_map.mp hm1 with ⟨za, _, hza⟩
        rcases Sym2.mem_map.mp hm2 with ⟨zb, _, hzb⟩
        have hrr : r' = r := by
          by_contra hne
          have hmatch : ∃ x : OmegaV H1 H0 P, u1 = φ r x := by
            rcases hi1 with ⟨x, hx⟩ | ⟨c, w, hx⟩
            · exact ⟨.inl x, hx⟩
            · exact ⟨.inr (.inl (c, w)), hx⟩
          rcases hmatch with ⟨xr, hxr⟩
          cases za with
          | inl _ => rw [h1MapOf_inl] at hza; exact hpd r' hr' r hr hne _ _ (hza.trans hxr)
          | inr u =>
            by_cases hs : u = H1.special
            · subst hs; rw [h1MapOf_inr_spec] at hza; exact hpd r' hr' r hr hne _ _ (hza.trans hxr)
            · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hza; exact hpd r' hr' r hr hne _ _ (hza.trans hxr)
        subst hrr
        have hpin : ∀ z : Fin 1 ⊕ Fin H1.v,
            proj (h1MapOf H1 H0 P (φ r') c' z) = P.parent c' ∨
            proj (h1MapOf H1 H0 P (φ r') c' z) = P.childIdx c' := by
          intro z; cases z with
          | inl _ => left; rw [h1MapOf_inl, hproj_inl]
          | inr u =>
            by_cases hs : u = H1.special
            · subst hs; right; rw [h1MapOf_inr_spec, hproj_inl]
            · left; rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs, hproj_ns]
        rw [← hza, ← hzb]
        rcases hpin za with ha | ha <;> rcases hpin zb with hb | hb
        · exact Or.inl (ha.trans hb.symm)
        · right; rw [ha, hb, P.baseGraph_adj_iff]; exact ⟨c', Or.inl ⟨rfl, rfl⟩⟩
        · right; rw [ha, hb, P.baseGraph_adj_iff]; exact ⟨c', Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inl (ha.trans hb.symm)
      · exfalso
        rcases Finset.mem_image.mp he' with ⟨ed, hed_m, hed⟩
        induction ed using Sym2.ind with
        | _ a1 b1 =>
          cases a1 with
          | inr w =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hed
            rcases hed with ⟨h1', _⟩ | ⟨h2', _⟩
            · exact hav1 r' hr' e' w h1'.symm
            · exact hav2 r' hr' e' w h2'.symm
          | inl _ =>
            cases b1 with
            | inr w =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hed
              rcases hed with ⟨_, h2'⟩ | ⟨_, h1'⟩
              · exact hav2 r' hr' e' w h2'.symm
              · exact hav1 r' hr' e' w h1'.symm
            | inl _ => exact H0.rooted.no_root_edge _ _ (H0.rooted.graph.mem_edgeFinset.mp hed_m)
    have hmap_walk : ∀ {u1 u2 : Fin n} (pw : G.Walk u1 u2),
        inBlock u1 →
        (∀ z ∈ pw.support, ∀ (r' : ι) (hr' : r' ∈ I) (e' : P.posH0) (w : Fin H0.v),
          z ≠ φ r' (.inr (.inr (e', w)))) →
        ∃ w : P.baseGraph.Walk (proj u1) (proj u2), w.length ≤ pw.length := by
      intro u1 u2 pw
      induction pw with
      | nil => intro _ _; exact ⟨.nil, le_rfl⟩
      | @cons s1 s2 _ hadj pw' ih =>
        intro hi1 hav
        have hi2 : inBlock s2 := hstay (.cons hadj .nil)
          (fun z hz => by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with hz1 | hz2
            · rw [hz1]; exact hav s1 List.mem_cons_self
            · rw [hz2]; exact hav s2 (List.mem_cons_of_mem _ pw'.start_mem_support))
          hi1
        rcases ih hi2 (fun z hz => hav z (List.mem_cons_of_mem _ hz)) with ⟨w', hw'⟩
        rcases hproj_step hadj hi1 hi2 (hav s1 List.mem_cons_self)
          (hav s2 (List.mem_cons_of_mem _ pw'.start_mem_support)) with heq | hadjP
        · exact ⟨w'.copy heq.symm rfl, by rw [SimpleGraph.Walk.length_copy]; simp; omega⟩
        · exact ⟨.cons hadjP w', by simp; omega⟩
    rcases hmap_walk path hstart_in havoid with ⟨w, hw_le⟩
    have h0_eq : proj (h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 0)) = e.val.1 := by
      rw [h0MapOf_inl0, hproj_inl]
    have h1_eq : proj (h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1)) = q := by
      rw [h0MapOf_inl1, he2, hproj_inl]
    let w' : P.baseGraph.Walk e.val.1 q := w.copy h0_eq h1_eq
    have hgt : 3 * a + 10 < w'.length := P.girth_gt e.val e.property q he2 w'
    have hlen_eq : w'.length = w.length := SimpleGraph.Walk.length_copy w h0_eq h1_eq
    omega

/-- Deterministic H1-isolation: in G_base = G_U ∪ ⋃_{r ∈ I} omegaEdges(φ_r),
any H1-copy rooted at φ_r0(.inl x0) must be one of the planted H1-copies rooted at φ_r0(.inl x0). -/
private lemma iso_H1_planted {a b n : ℕ} {ι : Type*} [DecidableEq ι]
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (I : Finset ι) (φ : ι → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ I, ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U)
    (hpd : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ z1 z2 : OmegaV H1 H0 P, φ r1 z1 ≠ φ r2 z2)
    (r0 : ι) (hr0 : r0 ∈ I) (x0 : Fin (P.numRoot + P.numChild))
    (f : Fin 1 ⊕ Fin H1.v ↪ Fin n)
    (hf_copy : IsCopyH1 H1 (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)) f)
    (hf_root : f (.inl 0) = φ r0 (.inl x0)) :
    ∃ c : Fin P.numChild, P.parent c = x0 ∧ f (.inr H1.special) = φ r0 (.inl (P.childIdx c)) := by
  classical
  let G := mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)
  have hcard_H1 : 3 ≤ Fintype.card (Fin 1 ⊕ Fin H1.v) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    by_contra hlt; push Not at hlt
    have hv1 : H1.v = 1 := by have := H1.hv_pos; omega
    have hdg := H1.deg_ge_two (.inl 0)
    have hsub : Finset.univ.filter (fun z => H1.rooted.graph.Adj (.inl 0) z) ⊆ {.inr ⟨0, by omega⟩} := by
      intro z hz; cases z with
      | inl i =>
        have : i = 0 := Subsingleton.elim i 0; subst this
        exact (H1.rooted.no_root_edge 0 0 (Finset.mem_filter.mp hz).2).elim
      | inr u => simp [show u = ⟨0, by omega⟩ from Fin.ext (by have := u.isLt; omega)]
    have hle1 : (Finset.univ.filter (fun z => H1.rooted.graph.Adj (.inl 0) z)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    omega
  -- Step 1: f avoids every planted H0-copy interior (using planted_H0_int_edge_mem + planted_H0_dist_gt)
  have hno_H0 : ∀ (r : ι) (hr : r ∈ I) (e : P.posH0) (z : Fin 1 ⊕ Fin H1.v) (w : Fin H0.v),
      f z ≠ φ r (.inr (.inr (e, w))) := by
    intro r hr e z w heq
    let g0 := h0MapOf H1 H0 P (φ r) (hdisjU r hr) e
    let Sint : Finset (Fin n) := Finset.univ.image (fun w0 : Fin H0.v => g0 (.inr w0))
    let p : Fin n := g0 (.inl 0)
    let q : Fin n := g0 (.inl 1)
    have hp_not : p ∉ Sint := fun hm => by rcases Finset.mem_image.mp hm with ⟨_, _, hw⟩; cases g0.injective hw
    have hq_not : q ∉ Sint := fun hm => by rcases Finset.mem_image.mp hm with ⟨_, _, hw⟩; cases g0.injective hw
    have hsep : ∀ u1 u2 : Fin n, u1 ∈ Sint → u2 ∉ Sint → G.Adj u1 u2 → u2 = p ∨ u2 = q := by
      intro u1 u2 hu1 hu2 hadj
      rcases Finset.mem_image.mp hu1 with ⟨w1, _, rfl⟩
      rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e hadj with ⟨z2, _, hz2⟩
      cases z2 with
      | inl i => fin_cases i; left; exact hz2.symm; right; exact hz2.symm
      | inr w2 => exact (hu2 (Finset.mem_image.mpr ⟨w2, Finset.mem_univ _, hz2⟩)).elim
    have hy_not : f (.inl 0) ∉ Sint := by
      rw [hf_root]; intro hm; rcases Finset.mem_image.mp hm with ⟨_, _, hw⟩
      by_cases hrr : r = r0
      · subst hrr; cases (φ r).injective hw
      · exact hpd r hr r0 hr0 hrr _ _ hw
    have hdist_H0 : ∀ (path : G.Walk p q), path.IsPath →
        (∀ u ∈ path.support, u ∈ Sint ∨ u = p ∨ u = q) →
        Fintype.card (Fin 1 ⊕ Fin H1.v) ≤ path.length := by
      intro path _ hsup
      have hgt := planted_H0_dist_gt H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e path
        (fun u hu => by rcases hsup u hu with hS | h1 | h2
                        · rcases Finset.mem_image.mp hS with ⟨w0, _, hw0⟩; exact Or.inl ⟨w0, hw0.symm⟩
                        · exact Or.inr (Or.inl h1)
                        · exact Or.inr (Or.inr h2))
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    by_cases hyp : f (.inl 0) = p
    · -- Peel degree-1 neighbor u0 = g0(.inr H0.r1_nbr) of p in Sint
      let u0 := g0 (.inr H0.r1_nbr)
      let Sint' := Sint.erase u0
      have hsep' : ∀ a1 a2 : Fin n, a1 ∈ Sint' → a2 ∉ Sint' → G.Adj a1 a2 → a2 = u0 ∨ a2 = q := by
        intro a1 a2 ha1 ha2 hadj
        by_cases h2u : a2 = u0
        · exact Or.inl h2u
        · have ha2_not : a2 ∉ Sint := fun hm => ha2 (Finset.mem_erase.mpr ⟨h2u, hm⟩)
          rcases hsep a1 a2 (Finset.erase_subset _ _ ha1) ha2_not hadj with rfl | rfl
          · rcases Finset.mem_image.mp (Finset.erase_subset _ _ ha1) with ⟨w1, _, hw1⟩
            rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e (hw1 ▸ hadj) with
              ⟨z2, hz2, hz2_eq⟩
            have hz2_0 : z2 = .inl 0 := g0.injective hz2_eq
            rw [hz2_0] at hz2
            have hw1_eq := Sum.inr.inj (H0.r1_unique_nbr (.inr w1) (H0.rooted.graph.symm.symm _ _ hz2))
            exact ((Finset.mem_erase.mp ha1).1 (hw1.symm.trans (by rw [hw1_eq]))).elim
          · exact Or.inr rfl
      have hex_in' : ∃ x' : Fin 1 ⊕ Fin H1.v, f x' ∈ Sint' := by
        by_cases hzu : f z = u0
        · have hdeg := H1.deg_ge_two z
          have hne_p : ∃ w' : Fin 1 ⊕ Fin H1.v, H1.rooted.graph.Adj z w' ∧ f w' ≠ p := by
            by_contra hall; push Not at hall
            have hle1 : (Finset.univ.filter fun w' => H1.rooted.graph.Adj z w').card ≤ 1 :=
              Finset.card_le_one.mpr fun w1 h1 w2 h2 =>
                f.injective ((hall w1 (Finset.mem_filter.mp h1).2).trans (hall w2 (Finset.mem_filter.mp h2).2).symm)
            omega
          rcases hne_p with ⟨w', hzw', hfw'p⟩
          have hadj_w : G.Adj u0 (f w') := hzu ▸ hf_copy z w' hzw'
          rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e hadj_w with
            ⟨z2, hz2, hz2_eq⟩
          cases z2 with
          | inl i =>
            fin_cases i
            · exact (hfw'p hz2_eq.symm).elim
            · have hfwq : f w' = q := hz2_eq.symm
              -- u0 and q are NOT adjacent in H0 (since dist_gt > 2)
              let hpq : H0.rooted.graph.Walk (.inl 0) (.inl 1) :=
                .cons H0.r1_adj (.cons hz2 .nil)
              have hgt := H0.dist_gt hpq
              change H1.v + 3 * a + 20 < 2 at hgt
              omega
          | inr w2 =>
            refine ⟨w', Finset.mem_erase.mpr ⟨fun heq' => ?_, Finset.mem_image.mpr ⟨w2, Finset.mem_univ _, hz2_eq⟩⟩⟩
            exact G.loopless.irrefl u0 (by rw [heq'] at hadj_w; exact hadj_w)
        · exact ⟨z, Finset.mem_erase.mpr ⟨hzu, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, heq.symm⟩⟩⟩
      rcases hex_in' with ⟨x', hx'⟩
      have hu0_not : u0 ∉ Sint' := Finset.notMem_erase _ _
      have hq_not' : q ∉ Sint' := fun hm => hq_not (Finset.erase_subset _ _ hm)
      have hdist' : ∀ (path : G.Walk u0 q), path.IsPath →
          (∀ u ∈ path.support, u ∈ Sint' ∨ u = u0 ∨ u = q) →
          Fintype.card (Fin 1 ⊕ Fin H1.v) ≤ path.length := by
        intro path _ hsup'
        have hpu0 : G.Adj p u0 := by
          rw [mkGraph_adj]; refine ⟨?_, fun h => by cases g0.injective h⟩
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
          rw [dif_pos hr]; apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, ?_⟩
          exact Finset.mem_image.mpr ⟨s(.inl 0, .inr H0.r1_nbr),
            H0.rooted.graph.mem_edgeFinset.mpr H0.r1_adj, rfl⟩
        let full : G.Walk p q := .cons hpu0 path
        have hgt := planted_H0_dist_gt H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e full
          (fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact Or.inr (Or.inl rfl)
            · rcases hsup' u hu' with hS | h1 | h2
              · rcases Finset.mem_image.mp (Finset.erase_subset _ _ hS) with ⟨w0, _, hw0⟩
                exact Or.inl ⟨w0, hw0.symm⟩
              · exact Or.inl ⟨H0.r1_nbr, h1⟩
              · exact Or.inr (Or.inr h2))
        simp only [full, SimpleGraph.Walk.length_cons, Fintype.card_sum, Fintype.card_fin] at hgt ⊢
        omega
      exact two_cut_no_short_entry H1.rooted.graph G hcard_H1 H1.two_connected f hf_copy
        Sint' u0 q hu0_not hq_not' hsep' hdist' x' (.inl 0) hx'
        (fun hm => hp_not (hyp ▸ Finset.erase_subset _ _ hm))
        (by rw [hyp]; intro h; cases g0.injective h)
        (by rw [hyp]; intro h; cases g0.injective h)
    · by_cases hyq : f (.inl 0) = q
      · -- Symmetrically peel degree-1 neighbor u1 = g0(.inr H0.r2_nbr) of q in Sint
        let u1 := g0 (.inr H0.r2_nbr)
        let Sint' := Sint.erase u1
        have hsep' : ∀ a1 a2 : Fin n, a1 ∈ Sint' → a2 ∉ Sint' → G.Adj a1 a2 → a2 = p ∨ a2 = u1 := by
          intro a1 a2 ha1 ha2 hadj
          by_cases h2u : a2 = u1
          · exact Or.inr h2u
          · have ha2_not : a2 ∉ Sint := fun hm => ha2 (Finset.mem_erase.mpr ⟨h2u, hm⟩)
            rcases hsep a1 a2 (Finset.erase_subset _ _ ha1) ha2_not hadj with rfl | rfl
            · exact Or.inl rfl
            · rcases Finset.mem_image.mp (Finset.erase_subset _ _ ha1) with ⟨w1, _, hw1⟩
              rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e (hw1 ▸ hadj) with
                ⟨z2, hz2, hz2_eq⟩
              have hz2_1 : z2 = .inl 1 := g0.injective hz2_eq
              rw [hz2_1] at hz2
              have hw1_eq := Sum.inr.inj (H0.r2_unique_nbr (.inr w1) (H0.rooted.graph.symm.symm _ _ hz2))
              exact ((Finset.mem_erase.mp ha1).1 (hw1.symm.trans (by rw [hw1_eq]))).elim
        have hex_in' : ∃ x' : Fin 1 ⊕ Fin H1.v, f x' ∈ Sint' := by
          by_cases hzu : f z = u1
          · have hdeg := H1.deg_ge_two z
            have hne_q : ∃ w' : Fin 1 ⊕ Fin H1.v, H1.rooted.graph.Adj z w' ∧ f w' ≠ q := by
              by_contra hall; push Not at hall
              have hle1 : (Finset.univ.filter fun w' => H1.rooted.graph.Adj z w').card ≤ 1 :=
                Finset.card_le_one.mpr fun w1 h1 w2 h2 =>
                  f.injective ((hall w1 (Finset.mem_filter.mp h1).2).trans (hall w2 (Finset.mem_filter.mp h2).2).symm)
              omega
            rcases hne_q with ⟨w', hzw', hfw'q⟩
            have hadj_w : G.Adj u1 (f w') := hzu ▸ hf_copy z w' hzw'
            rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e hadj_w with
              ⟨z2, hz2, hz2_eq⟩
            cases z2 with
            | inl i =>
              fin_cases i
              · let hpq : H0.rooted.graph.Walk (.inl 0) (.inl 1) :=
                  .cons (H0.rooted.graph.symm.symm _ _ hz2) (.cons (H0.rooted.graph.symm.symm _ _ H0.r2_adj) .nil)
                have hgt := H0.dist_gt hpq
                change H1.v + 3 * a + 20 < 2 at hgt
                omega
              · exact (hfw'q hz2_eq.symm).elim
            | inr w2 =>
              refine ⟨w', Finset.mem_erase.mpr ⟨fun heq' => ?_, Finset.mem_image.mpr ⟨w2, Finset.mem_univ _, hz2_eq⟩⟩⟩
              exact G.loopless.irrefl u1 (by rw [heq'] at hadj_w; exact hadj_w)
          · exact ⟨z, Finset.mem_erase.mpr ⟨hzu, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, heq.symm⟩⟩⟩
        rcases hex_in' with ⟨x', hx'⟩
        have hdist' : ∀ (path : G.Walk p u1), path.IsPath →
            (∀ u ∈ path.support, u ∈ Sint' ∨ u = p ∨ u = u1) →
            Fintype.card (Fin 1 ⊕ Fin H1.v) ≤ path.length := by
          intro path _ hsup'
          have hu1q : G.Adj u1 q := by
            rw [mkGraph_adj]; refine ⟨?_, fun h => by cases g0.injective h⟩
            apply Finset.mem_union_right
            refine Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
            rw [dif_pos hr]; apply Finset.mem_union_right
            refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, ?_⟩
            exact Finset.mem_image.mpr ⟨s(.inr H0.r2_nbr, .inl 1),
              H0.rooted.graph.mem_edgeFinset.mpr (H0.rooted.graph.symm.symm _ _ H0.r2_adj), rfl⟩
          let full : G.Walk p q := path.append (.cons hu1q .nil)
          have hgt := planted_H0_dist_gt H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e full
            (fun u hu => by
              rw [SimpleGraph.Walk.support_append] at hu
              rcases List.mem_append.mp hu with hL | hR
              · rcases hsup' u hL with hS | h1 | h2
                · rcases Finset.mem_image.mp (Finset.erase_subset _ _ hS) with ⟨w0, _, hw0⟩
                  exact Or.inl ⟨w0, hw0.symm⟩
                · exact Or.inr (Or.inl h1)
                · exact Or.inl ⟨H0.r2_nbr, h2⟩
              · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
                  List.mem_cons, List.not_mem_nil, or_false] at hR
                exact Or.inr (Or.inr hR))
          simp only [full, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil, Fintype.card_sum, Fintype.card_fin] at hgt ⊢
          omega
        exact two_cut_no_short_entry H1.rooted.graph G hcard_H1 H1.two_connected f hf_copy
          Sint' p u1 (fun hm => hp_not (Finset.erase_subset _ _ hm)) (Finset.notMem_erase _ _)
          hsep' hdist' x' (.inl 0) hx'
          (fun hm => hq_not (hyq ▸ Finset.erase_subset _ _ hm))
          (by rw [hyq]; intro h; cases g0.injective h)
          (by rw [hyq]; intro h; cases g0.injective h)
      · exact two_cut_no_short_entry H1.rooted.graph G hcard_H1 H1.two_connected f hf_copy
          Sint p q hp_not hq_not hsep hdist_H0
          z (.inl 0) (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, heq.symm⟩) hy_not hyp hyq
  -- Step 2: f stays in a single planted H1-copy (r0, c) via two_conn_in_single_H1
  have hsingle_copy : ∃ c : Fin P.numChild,
      ∀ z : Fin 1 ⊕ Fin H1.v, f z ∈ Set.range (h1MapOf H1 H0 P (φ r0) c) :=
    two_conn_in_single_H1 H1 H0 P E_U hEU_in_U I φ hdisjU hpd
      H1.rooted.graph hcard_H1 H1.two_connected r0 hr0 f hf_copy hno_H0
      (.inl 0) ⟨.inl x0, hf_root, fun _ _ h => by cases h⟩
  -- Step 3: f is an isomorphism onto h1MapOf(r0, c); apply root_unique_max_deg + special_fixed
  rcases hsingle_copy with ⟨c, hrg⟩
  let g1 := h1MapOf H1 H0 P (φ r0) c
  have hbij_f : ∀ z : Fin 1 ⊕ Fin H1.v, ∃ w : Fin 1 ⊕ Fin H1.v, g1 w = f z := fun z => hrg z
  let ψ_fun : (Fin 1 ⊕ Fin H1.v) → (Fin 1 ⊕ Fin H1.v) := fun z => Classical.choose (hbij_f z)
  have hψ_spec : ∀ z, g1 (ψ_fun z) = f z := fun z => Classical.choose_spec (hbij_f z)
  have hψ_inj : Function.Injective ψ_fun := fun z1 z2 h =>
    f.injective ((hψ_spec z1).symm.trans (by rw [h]; exact hψ_spec z2))
  have hψ_bij : Function.Bijective ψ_fun := Finite.injective_iff_bijective.mp hψ_inj
  let ψ_eq : Equiv.Perm (Fin 1 ⊕ Fin H1.v) := Equiv.ofBijective ψ_fun hψ_bij
  have hchild_inj : ∀ c1 c2 : Fin P.numChild, P.childIdx c1 = P.childIdx c2 → c1 = c2 := by
    intro c1 c2 h
    have hv := congrArg Fin.val h
    change P.numRoot + c1.val = P.numRoot + c2.val at hv
    exact Fin.ext (by omega)
  have hψ_adj : ∀ z1 z2, H1.rooted.graph.Adj z1 z2 → H1.rooted.graph.Adj (ψ_eq z1) (ψ_eq z2) := by
    intro z1 z2 hadj
    have hG := hf_copy z1 z2 hadj
    rw [← hψ_spec z1, ← hψ_spec z2] at hG
    have hno_U1 : ∀ w : Fin 1 ⊕ Fin H1.v, g1 w ∉ P.U := by
      intro w; cases w with
      | inl _ => rw [h1MapOf_inl]; exact hdisjU r0 hr0 _
      | inr u =>
        by_cases hs : u = H1.special
        · subst hs; rw [h1MapOf_inr_spec]; exact hdisjU r0 hr0 _
        · rw [h1MapOf_inr_ne H1 H0 P (φ r0) c hs]; exact hdisjU r0 hr0 _
    rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U I φ hdisjU hG with
      ⟨hU1, _⟩ | ⟨r', hr', c', hc'⟩ | ⟨r', hr', e', he'⟩
    · exact (hno_U1 (ψ_fun z1) hU1).elim
    · rcases Finset.mem_image.mp hc' with ⟨ed, hed_m, hed⟩
      have hm1 : g1 (ψ_fun z1) ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
      have hm2 : g1 (ψ_fun z2) ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
      rcases Sym2.mem_map.mp hm1 with ⟨za, _, hza⟩
      rcases Sym2.mem_map.mp hm2 with ⟨zb, _, hzb⟩
      have hrr : r' = r0 := by
        by_contra hne
        have h1_in : ∃ x : OmegaV H1 H0 P, g1 (ψ_fun z1) = φ r0 x := by
          cases ψ_fun z1 with
          | inl i => exact ⟨.inl (P.parent c), h1MapOf_inl _ _ _ _ _ i⟩
          | inr u =>
            by_cases hs : u = H1.special
            · subst hs; exact ⟨.inl (P.childIdx c), h1MapOf_inr_spec _ _ _ _ _⟩
            · exact ⟨.inr (.inl (c, ⟨u, hs⟩)), h1MapOf_inr_ne H1 H0 P (φ r0) c hs⟩
        rcases h1_in with ⟨x0', hx0'⟩
        cases za with
        | inl _ => rw [h1MapOf_inl] at hza; exact hpd r' hr' r0 hr0 hne _ _ (hza.trans hx0')
        | inr u =>
          by_cases hs : u = H1.special
          · subst hs; rw [h1MapOf_inr_spec] at hza; exact hpd r' hr' r0 hr0 hne _ _ (hza.trans hx0')
          · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hza; exact hpd r' hr' r0 hr0 hne _ _ (hza.trans hx0')
      subst hrr
      have hcc : c' = c := by
        by_contra hne
        have hsk_only : ∀ w1 w2 : Fin 1 ⊕ Fin H1.v,
            h1MapOf H1 H0 P (φ r') c' w2 = g1 w1 →
            (∃ x : Fin (P.numRoot + P.numChild), (x = P.parent c ∨ x = P.childIdx c) ∧
              (x = P.parent c' ∨ x = P.childIdx c') ∧ g1 w1 = φ r' (.inl x)) := by
          intro w1 w2 heq
          cases w1 with
          | inl i1 =>
            rw [h1MapOf_inl] at heq
            cases w2 with
            | inl i2 =>
              rw [h1MapOf_inl] at heq
              exact ⟨P.parent c, Or.inl rfl, Or.inl (Sum.inl.inj ((φ r').injective heq)).symm,
                h1MapOf_inl _ _ _ _ _ i1⟩
            | inr u =>
              by_cases hs : u = H1.special
              · subst hs; rw [h1MapOf_inr_spec] at heq
                exact ⟨P.parent c, Or.inl rfl, Or.inr (Sum.inl.inj ((φ r').injective heq)).symm,
                  h1MapOf_inl _ _ _ _ _ i1⟩
              · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at heq; cases (φ r').injective heq
          | inr u1 =>
            by_cases hs1 : u1 = H1.special
            · subst hs1; rw [h1MapOf_inr_spec] at heq
              cases w2 with
              | inl _ =>
                rw [h1MapOf_inl] at heq
                exact ⟨P.childIdx c, Or.inr rfl, Or.inl (Sum.inl.inj ((φ r').injective heq)).symm,
                  h1MapOf_inr_spec _ _ _ _ _⟩
              | inr u2 =>
                by_cases hs2 : u2 = H1.special
                · subst hs2; rw [h1MapOf_inr_spec] at heq
                  exact ⟨P.childIdx c, Or.inr rfl, Or.inr (Sum.inl.inj ((φ r').injective heq)).symm,
                    h1MapOf_inr_spec _ _ _ _ _⟩
                · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs2] at heq; cases (φ r').injective heq
            · rw [h1MapOf_inr_ne H1 H0 P (φ r') c hs1] at heq
              cases w2 with
              | inl _ => rw [h1MapOf_inl] at heq; cases (φ r').injective heq
              | inr u2 =>
                by_cases hs2 : u2 = H1.special
                · subst hs2; rw [h1MapOf_inr_spec] at heq; cases (φ r').injective heq
                · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs2] at heq
                  exact (hne (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj ((φ r').injective heq)))).1).elim
        rcases hsk_only (ψ_fun z1) za hza with ⟨x1, hx1c, hx1c', hgx1⟩
        rcases hsk_only (ψ_fun z2) zb hzb with ⟨x2, hx2c, hx2c', hgx2⟩
        have hne_x : x1 ≠ x2 := fun h => by
          have : g1 (ψ_fun z1) = g1 (ψ_fun z2) := hgx1.trans (by rw [h]; exact hgx2.symm)
          exact G.loopless.irrefl _ (this ▸ hG)
        have hmax_c : max x1.val x2.val = (P.childIdx c).val := by
          have hlt := P.parent_lt c
          rcases hx1c with h1 | h1 <;> rcases hx2c with h2 | h2
          · exact (hne_x (h1.trans h2.symm)).elim
          · rw [h1, h2]; exact max_eq_right (by change (P.parent c).val ≤ P.numRoot + c.val; omega)
          · rw [h1, h2]; exact max_eq_left (by change (P.parent c).val ≤ P.numRoot + c.val; omega)
          · exact (hne_x (h1.trans h2.symm)).elim
        have hmax_c' : max x1.val x2.val = (P.childIdx c').val := by
          have hlt := P.parent_lt c'
          rcases hx1c' with h1 | h1 <;> rcases hx2c' with h2 | h2
          · exact (hne_x (h1.trans h2.symm)).elim
          · rw [h1, h2]; exact max_eq_right (by change (P.parent c').val ≤ P.numRoot + c'.val; omega)
          · rw [h1, h2]; exact max_eq_left (by change (P.parent c').val ≤ P.numRoot + c'.val; omega)
          · exact (hne_x (h1.trans h2.symm)).elim
        exact hne (hchild_inj c' c (Fin.ext (hmax_c'.symm.trans hmax_c)))
      subst hcc
      have heq_ed : ed = s(ψ_fun z1, ψ_fun z2) := by
        apply Sym2.map.injective g1.injective
        rw [hed]; rfl
      rw [heq_ed] at hed_m
      exact H1.rooted.graph.mem_edgeFinset.mp hed_m
    · rcases Finset.mem_image.mp he' with ⟨ed, hed_m, hed⟩
      induction ed using Sym2.ind with
      | _ a1 b1 =>
        cases a1 with
        | inr w =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hed
          rcases hed with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact (hno_H0 r' hr' e' z1 w ((hψ_spec z1).symm.trans h1.symm)).elim
          · exact (hno_H0 r' hr' e' z2 w ((hψ_spec z2).symm.trans h2.symm)).elim
        | inl _ =>
          cases b1 with
          | inr w =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hed
            rcases hed with ⟨_, h2⟩ | ⟨_, h1⟩
            · exact (hno_H0 r' hr' e' z2 w ((hψ_spec z2).symm.trans h2.symm)).elim
            · exact (hno_H0 r' hr' e' z1 w ((hψ_spec z1).symm.trans h1.symm)).elim
          | inl _ => exact (H0.rooted.no_root_edge _ _ (H0.rooted.graph.mem_edgeFinset.mp hed_m)).elim
  -- Since ψ_eq is an injective homomorphism on a finite graph preserving all edges, it's a graph iso!
  have hψ_iso : ∀ z1 z2, H1.rooted.graph.Adj (ψ_eq z1) (ψ_eq z2) ↔ H1.rooted.graph.Adj z1 z2 := by
    let E1 := H1.rooted.graph.edgeFinset
    let mapE : Sym2 (Fin 1 ⊕ Fin H1.v) → Sym2 (Fin 1 ⊕ Fin H1.v) := Sym2.map ψ_eq
    have hmap_sub : E1.image mapE ⊆ E1 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
      induction e0 using Sym2.ind with
      | _ a b => exact H1.rooted.graph.mem_edgeFinset.mpr (hψ_adj a b (H1.rooted.graph.mem_edgeFinset.mp he0))
    have hmap_eq : E1.image mapE = E1 :=
      Finset.eq_of_subset_of_card_le hmap_sub
        (by rw [Finset.card_image_of_injective _ (Sym2.map.injective ψ_eq.injective)])
    intro z1 z2
    refine ⟨fun h => ?_, hψ_adj z1 z2⟩
    have hm : s(ψ_eq z1, ψ_eq z2) ∈ E1.image mapE := hmap_eq.symm ▸ H1.rooted.graph.mem_edgeFinset.mpr h
    rcases Finset.mem_image.mp hm with ⟨e0, he0, heq⟩
    have h0 : e0 = s(z1, z2) := Sym2.map.injective ψ_eq.injective (by simpa [mapE] using heq)
    rw [h0] at he0; exact H1.rooted.graph.mem_edgeFinset.mp he0
  let iso : H1.rooted.graph ≃g H1.rooted.graph := ⟨ψ_eq, fun {a b} => hψ_iso a b⟩
  have hfix0 : iso (.inl 0) = .inl 0 := by
    by_contra hne
    cases h : iso (.inl 0) with
    | inl i => exact hne (h.trans (congrArg Sum.inl (Subsingleton.elim i 0)))
    | inr u =>
      have hlt := H1.root_unique_max_deg u
      have heq_deg : (Finset.univ.filter fun z => H1.rooted.graph.Adj (.inr u) z).card =
          (Finset.univ.filter fun z => H1.rooted.graph.Adj (.inl 0) z).card := by
        rw [← h]
        refine Finset.card_bij (fun z _ => iso.symm z) ?_ ?_ ?_
        · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact iso.map_rel_iff.mp (by simpa using hz)
        · intro z1 _ z2 _ heq; exact iso.symm.injective heq
        · intro z hz; exact ⟨iso z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            iso.map_rel_iff.mpr (Finset.mem_filter.mp hz).2⟩, iso.symm_apply_apply z⟩
      omega
  have hfix_sp : iso (.inr H1.special) = .inr H1.special := H1.special_fixed iso hfix0
  refine ⟨c, ?_, ?_⟩
  · have h0 : g1 (iso (.inl 0)) = f (.inl 0) := hψ_spec (.inl 0)
    rw [hfix0, hf_root, h1MapOf_inl] at h0
    exact Sum.inl.inj ((φ r0).injective h0)
  · have hs : g1 (iso (.inr H1.special)) = f (.inr H1.special) := hψ_spec (.inr H1.special)
    rw [hfix_sp, h1MapOf_inr_spec] at hs
    exact hs.symm

/-- Deterministic H0-isolation: in G_base = G_U ∪ ⋃_{r ∈ I} omegaEdges(φ_r),
no H0-copy (in either orientation) can connect a forbidden pair e0 ∈ P.forbH0 in block r0. -/
private lemma iso_H0_planted {a b n : ℕ} {ι : Type*} [DecidableEq ι]
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (I : Finset ι) (φ : ι → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ I, ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U)
    (hpd : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ z1 z2 : OmegaV H1 H0 P, φ r1 z1 ≠ φ r2 z2)
    (r0 : ι) (hr0 : r0 ∈ I)
    (e0 : Fin (P.numRoot + P.numChild) × (Fin (P.numRoot + P.numChild) ⊕ Fin n))
    (he0 : e0 ∈ P.forbH0)
    (f : Fin 2 ⊕ Fin H0.v ↪ Fin n)
    (hf_copy : IsCopyH0 H0 (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)) f)
    (hf_roots :
      (f (.inl 0) = φ r0 (.inl e0.1) ∧ f (.inl 1) = (match e0.2 with | .inl q => φ r0 (.inl q) | .inr u => u)) ∨
      (f (.inl 1) = φ r0 (.inl e0.1) ∧ f (.inl 0) = (match e0.2 with | .inl q => φ r0 (.inl q) | .inr u => u))) :
    False := by
  classical
  let G := mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)
  let tgt : Fin n := match e0.2 with | .inl q => φ r0 (.inl q) | .inr u => u
  let fInt : Fin H0.v ↪ Fin n := ⟨fun w => f (.inr w), fun w1 w2 h => Sum.inr.inj (f.injective h)⟩
  have hfInt_adj : ∀ w1 w2 : Fin H0.v, H0.rooted.interiorGraph.Adj w1 w2 → G.Adj (fInt w1) (fInt w2) :=
    fun w1 w2 h => hf_copy (.inr w1) (.inr w2) h
  have hv_gt_3a : 3 * a + 18 < H0.v := by
    have hconn := H0.interior_conn.preconnected H0.r1_nbr H0.r2_nbr
    obtain ⟨pw⟩ := hconn
    let pp := pw.toPath
    have hnd : pp.val.support.Nodup := pp.property.support_nodup
    have hcard_le : pp.val.support.length ≤ H0.v := by
      simpa using hnd.length_le_card
    have hlen_lt : pp.val.length < H0.v := by have := pp.val.length_support; omega
    let pwG : H0.rooted.graph.Walk (.inl 0) (.inl 1) :=
      .cons H0.r1_adj ((pp.val.map ⟨Sum.inr, fun h => h⟩).append (.cons (H0.rooted.graph.symm.symm _ _ H0.r2_adj) .nil))
    have hgt := H0.dist_gt pwG
    have hlen_pwG : pwG.length = pp.val.length + 2 := by
      simp [pwG, SimpleGraph.Walk.length_append]
    omega
  have hcard_int : 3 ≤ Fintype.card (Fin H0.v) := by
    rw [Fintype.card_fin]; omega
  by_cases hhit : ∃ (r : ι) (hr : r ∈ I) (e : P.posH0) (w0 : Fin H0.v) (w' : Fin H0.v),
      fInt w0 = φ r (.inr (.inr (e, w')))
  · -- Case A: fInt hits some planted H0-copy interior (r, e)
    rcases hhit with ⟨r, hr, e, w0, w0', hw0⟩
    let g0 := h0MapOf H1 H0 P (φ r) (hdisjU r hr) e
    let Sint : Finset (Fin n) := Finset.univ.image (fun w : Fin H0.v => g0 (.inr w))
    let p : Fin n := g0 (.inl 0)
    let q : Fin n := g0 (.inl 1)
    let T : Finset (Fin H0.v) := Finset.univ.filter (fun w => fInt w ∈ Sint)
    have hp_not : p ∉ Sint := fun hm => by rcases Finset.mem_image.mp hm with ⟨_, _, hw⟩; cases g0.injective hw
    have hq_not : q ∉ Sint := fun hm => by rcases Finset.mem_image.mp hm with ⟨_, _, hw⟩; cases g0.injective hw
    have hp_ne_q : p ≠ q := fun h => by cases g0.injective h
    have hsep_in : ∀ u1 u2 : Fin n, u1 ∈ Sint → u2 ∉ Sint → G.Adj u1 u2 → u2 = p ∨ u2 = q := by
      intro u1 u2 hu1 hu2 hadj
      rcases Finset.mem_image.mp hu1 with ⟨w1, _, rfl⟩
      rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e hadj with ⟨z2, _, hz2⟩
      cases z2 with
      | inl i => fin_cases i; exact Or.inl hz2.symm; exact Or.inr hz2.symm
      | inr w2 => exact (hu2 (Finset.mem_image.mpr ⟨w2, Finset.mem_univ _, hz2⟩)).elim
    have hcut_le : (Finset.univ.filter fun pr : Fin H0.v × Fin H0.v =>
        pr.1 ∈ T ∧ pr.2 ∈ Tᶜ ∧ H0.rooted.interiorGraph.Adj pr.1 pr.2).card ≤ 2 := by
      let cutS := Finset.univ.filter fun pr : Fin H0.v × Fin H0.v =>
        pr.1 ∈ T ∧ pr.2 ∈ Tᶜ ∧ H0.rooted.interiorGraph.Adj pr.1 pr.2
      have huniq_p : ∀ pr1 pr2 : Fin H0.v × Fin H0.v,
          pr1 ∈ cutS → fInt pr1.2 = p → pr2 ∈ cutS → fInt pr2.2 = p → pr1 = pr2 := by
        intro pr1 pr2 h1 hp1 h2 hp2
        have h2eq : pr1.2 = pr2.2 := fInt.injective (hp1.trans hp2.symm)
        have h1eq_fn : ∀ pr : Fin H0.v × Fin H0.v, pr ∈ cutS → fInt pr.2 = p →
            fInt pr.1 = g0 (.inr H0.r1_nbr) := by
          intro pr hpr hpp
          have hmem := (Finset.mem_filter.mp hpr).2
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem.1).2 with ⟨w1, _, hw1⟩
          have hadj : G.Adj (g0 (.inr w1)) p := by rw [hw1, ← hpp]; exact hfInt_adj pr.1 pr.2 hmem.2.2
          rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e hadj with
            ⟨z2, hz2, hz2_eq⟩
          have hz2_0 : z2 = .inl 0 := g0.injective hz2_eq
          rw [hz2_0] at hz2
          have hw1_eq := Sum.inr.inj (H0.r1_unique_nbr (.inr w1) (H0.rooted.graph.symm.symm _ _ hz2))
          rw [← hw1, hw1_eq]
        have h1eq : pr1.1 = pr2.1 := fInt.injective ((h1eq_fn pr1 h1 hp1).trans (h1eq_fn pr2 h2 hp2).symm)
        exact Prod.ext h1eq h2eq
      have huniq_q : ∀ pr1 pr2 : Fin H0.v × Fin H0.v,
          pr1 ∈ cutS → fInt pr1.2 = q → pr2 ∈ cutS → fInt pr2.2 = q → pr1 = pr2 := by
        intro pr1 pr2 h1 hq1 h2 hq2
        have h2eq : pr1.2 = pr2.2 := fInt.injective (hq1.trans hq2.symm)
        have h1eq_fn : ∀ pr : Fin H0.v × Fin H0.v, pr ∈ cutS → fInt pr.2 = q →
            fInt pr.1 = g0 (.inr H0.r2_nbr) := by
          intro pr hpr hqq
          have hmem := (Finset.mem_filter.mp hpr).2
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem.1).2 with ⟨w1, _, hw1⟩
          have hadj : G.Adj (g0 (.inr w1)) q := by rw [hw1, ← hqq]; exact hfInt_adj pr.1 pr.2 hmem.2.2
          rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e hadj with
            ⟨z2, hz2, hz2_eq⟩
          have hz2_1 : z2 = .inl 1 := g0.injective hz2_eq
          rw [hz2_1] at hz2
          have hw1_eq := Sum.inr.inj (H0.r2_unique_nbr (.inr w1) (H0.rooted.graph.symm.symm _ _ hz2))
          rw [← hw1, hw1_eq]
        have h1eq : pr1.1 = pr2.1 := fInt.injective ((h1eq_fn pr1 h1 hq1).trans (h1eq_fn pr2 h2 hq2).symm)
        exact Prod.ext h1eq h2eq
      have hsub : cutS ⊆ (cutS.filter (fun pr => fInt pr.2 = p)) ∪ (cutS.filter (fun pr => fInt pr.2 = q)) := by
        intro pr hpr
        have hmem := (Finset.mem_filter.mp hpr).2
        have h2_not : fInt pr.2 ∉ Sint := fun hm =>
          (Finset.mem_compl.mp hmem.2.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        rcases hsep_in (fInt pr.1) (fInt pr.2) (Finset.mem_filter.mp hmem.1).2 h2_not
          (hfInt_adj pr.1 pr.2 hmem.2.2) with hp | hq
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, hp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpr, hq⟩)
      have hc1 : (cutS.filter (fun pr => fInt pr.2 = p)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb =>
          huniq_p a b (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
            (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
      have hc2 : (cutS.filter (fun pr => fInt pr.2 = q)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb =>
          huniq_q a b (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
            (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
      calc cutS.card ≤ ((cutS.filter (fun pr => fInt pr.2 = p)) ∪
              (cutS.filter (fun pr => fInt pr.2 = q))).card := Finset.card_le_card hsub
        _ ≤ (cutS.filter (fun pr => fInt pr.2 = p)).card +
            (cutS.filter (fun pr => fInt pr.2 = q)).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add hc1 hc2
    have hsmall : T.card ≤ 3 * a ∨ Tᶜ.card ≤ 3 * a := by
      by_contra h; push Not at h
      have hge := H0.interior_edge_cut T h.1 h.2
      omega
    rcases hsmall with hT_sm | hTc_sm
    · -- Subcase A2: 1 ≤ |T| ≤ 3*a
      have hTc_ge : 3 ≤ Tᶜ.card := by
        have := Finset.card_compl T; rw [Fintype.card_fin] at this; omega
      have hex_y : ∃ y : Fin H0.v, y ∈ Tᶜ ∧ fInt y ≠ p ∧ fInt y ≠ q := by
        let bad := Tᶜ.filter (fun y => fInt y = p ∨ fInt y = q)
        have hbad_le : bad.card ≤ 2 := by
          have hsub : bad ⊆ (bad.filter (fun y => fInt y = p)) ∪ (bad.filter (fun y => fInt y = q)) := by
            intro y hy; rcases (Finset.mem_filter.mp hy).2 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h2⟩)
          have c1 : (bad.filter (fun y => fInt y = p)).card ≤ 1 :=
            Finset.card_le_one.mpr fun a ha b hb =>
              fInt.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          have c2 : (bad.filter (fun y => fInt y = q)).card ≤ 1 :=
            Finset.card_le_one.mpr fun a ha b hb =>
              fInt.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
        have hlt : bad.card < Tᶜ.card := by omega
        obtain ⟨y, hyT, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨y, hyT, ?_, ?_⟩ <;> intro heq <;> exact hyn (Finset.mem_filter.mpr ⟨hyT, by simp [heq]⟩)
      rcases hex_y with ⟨y, hyT, hyp, hyq⟩
      have hx_in : fInt w0 ∈ Sint := Finset.mem_image.mpr ⟨w0', Finset.mem_univ _, hw0.symm⟩
      have hy_not : fInt y ∉ Sint := fun hm =>
        (Finset.mem_compl.mp hyT) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      rcases two_cut_no_short_entry_ex H0.rooted.interiorGraph G hcard_int
        H0.interior_two_connected fInt hfInt_adj Sint p q hp_not hq_not hsep_in
        w0 y hx_in hy_not hyp hyq with ⟨path, _, hsup, hlen_le⟩
      have hgt := planted_H0_dist_gt H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e path
        (fun z hz => by rcases hsup z hz with hS | h1 | h2
                        · rcases Finset.mem_image.mp hS with ⟨w, _, hw⟩; exact Or.inl ⟨w, hw.symm⟩
                        · exact Or.inr (Or.inl h1)
                        · exact Or.inr (Or.inr h2))
      have : (Finset.univ.filter (fun v : Fin H0.v => fInt v ∈ Sint)).card = T.card := rfl
      omega
    · -- Subcase A1 or A3: |Tᶜ| ≤ 3*a
      by_cases hTc_empty : Tᶜ = ∅
      · -- Subcase A1: T = univ (fInt fills all of int(r, e))
        have hT_all : ∀ w : Fin H0.v, fInt w ∈ Sint := by
          intro w
          by_contra hnot
          have hm : w ∈ Tᶜ := Finset.mem_compl.mpr (fun h => hnot (Finset.mem_filter.mp h).2)
          rw [hTc_empty] at hm; exact Finset.notMem_empty _ hm
        have hnot_src_int : φ r0 (.inl e0.1) ∉ Sint := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨w', _, hw'⟩
          by_cases hrr : r = r0
          · subst hrr; cases (φ r).injective hw'
          · exact hpd r hr r0 hr0 hrr _ _ hw'
        have hnot_tgt_int : tgt ∉ Sint := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨w', _, hw'⟩
          cases he02 : e0.2 with
          | inl q0 =>
            have ht : tgt = φ r0 (.inl q0) := by change (match e0.2 with | .inl q => φ r0 (.inl q) | .inr u => u) = _; rw [he02]
            rw [ht] at hw'
            by_cases hrr : r = r0
            · subst hrr; cases (φ r).injective hw'
            · exact hpd r hr r0 hr0 hrr _ _ hw'
          | inr u0 =>
            have ht : tgt = u0 := by change (match e0.2 with | .inl q => φ r0 (.inl q) | .inr u => u) = _; rw [he02]
            rw [ht] at hw'
            exact hdisjU r hr _ (hw'.symm ▸ P.forbH0_in_U e0 he0 u0 he02)
        have hroot_in_pq : ∀ i : Fin 2, f (.inl i) = p ∨ f (.inl i) = q := by
          intro i
          have hw_nbr : ∃ w : Fin H0.v, H0.rooted.graph.Adj (.inl i) (.inr w) := by
            fin_cases i; exact ⟨H0.r1_nbr, H0.r1_adj⟩; exact ⟨H0.r2_nbr, H0.r2_adj⟩
          rcases hw_nbr with ⟨w, hwadj⟩
          have hadj : G.Adj (fInt w) (f (.inl i)) := hf_copy (.inr w) (.inl i) (H0.rooted.graph.symm.symm _ _ hwadj)
          have hnot_int : f (.inl i) ∉ Sint := by
            rcases hf_roots with ⟨h0, h1⟩ | ⟨h1, h0⟩
            · fin_cases i
              · change f (.inl 0) ∉ Sint; rwa [h0]
              · change f (.inl 1) ∉ Sint; rwa [h1]
            · fin_cases i
              · change f (.inl 0) ∉ Sint; rwa [h0]
              · change f (.inl 1) ∉ Sint; rwa [h1]
          exact hsep_in (fInt w) (f (.inl i)) (hT_all w) hnot_int hadj
        have hne_01 : f (.inl 0) ≠ f (.inl 1) := fun h => by cases f.injective h
        have hpair : (φ r0 (.inl e0.1) = p ∧ tgt = q) ∨ (φ r0 (.inl e0.1) = q ∧ tgt = p) := by
          have h0_pq := hroot_in_pq 0
          have h1_pq := hroot_in_pq 1
          rcases hf_roots with ⟨h0, h1⟩ | ⟨h1, h0⟩
          · rw [h0] at h0_pq; rw [h1] at h1_pq
            have hne_st : φ r0 (.inl e0.1) ≠ tgt := fun h => hne_01 (h0.trans (h.trans h1.symm))
            rcases h0_pq with ha | ha <;> rcases h1_pq with hb | hb
            · exact (hne_st (ha.trans hb.symm)).elim
            · exact Or.inl ⟨ha, hb⟩
            · exact Or.inr ⟨ha, hb⟩
            · exact (hne_st (ha.trans hb.symm)).elim
          · rw [h1] at h1_pq; rw [h0] at h0_pq
            have hne_st : φ r0 (.inl e0.1) ≠ tgt := fun h => hne_01 (h0.trans (h.symm.trans h1.symm))
            rcases h1_pq with ha | ha <;> rcases h0_pq with hb | hb
            · exact (hne_st (ha.trans hb.symm)).elim
            · exact Or.inl ⟨ha, hb⟩
            · exact Or.inr ⟨ha, hb⟩
            · exact (hne_st (ha.trans hb.symm)).elim
        have hdisj := P.forbH0_disj e0 he0
        cases he02 : e0.2 with
        | inr u0 =>
          have hq_u : tgt = u0 := by change (match e0.2 with | .inl q => φ r0 (.inl q) | .inr u => u) = _; rw [he02]
          have hu_inU : u0 ∈ P.U := P.forbH0_in_U e0 he0 u0 he02
          rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · have hp_eq : p = φ r (.inl e.val.1) := h0MapOf_inl0 _ _ _ _ _ _
            have hrr : r = r0 := by
              by_contra hne; exact hpd r hr r0 hr0 hne _ _ (hp_eq.symm.trans h0.symm)
            subst hrr
            have he1 : e.val.1 = e0.1 := Sum.inl.inj ((φ r).injective (hp_eq.symm.trans h0.symm))
            have he2 : e.val.2 = .inr u0 := by
              cases he2c : e.val.2 with
              | inl q1 =>
                have : φ r (.inl q1) = u0 := by
                  have hq' : q = φ r (.inl q1) := by change h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1) = _; rw [h0MapOf_inl1, he2c]
                  exact hq'.symm.trans (h1.symm.trans hq_u)
                exact (hdisjU r hr _ (this ▸ hu_inU)).elim
              | inr u1 =>
                have : u1 = u0 := by
                  have hq' : q = u1 := by change h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1) = _; rw [h0MapOf_inl1, he2c]
                  exact hq'.symm.trans (h1.symm.trans hq_u)
                rw [this]
            have he_eq : e.val = e0 := Prod.ext he1 (he2.trans he02.symm)
            exact hdisj.1 (he_eq ▸ e.property)
          · have hp_eq : p = φ r (.inl e.val.1) := h0MapOf_inl0 _ _ _ _ _ _
            have : p = u0 := h1.symm.trans hq_u
            have hU_p : p ∈ P.U := this ▸ hu_inU
            exact hdisjU r hr _ (hp_eq ▸ hU_p)
        | inl q0 =>
          have h1_eq : tgt = φ r0 (.inl q0) := by change (match e0.2 with | .inl q => φ r0 (.inl q) | .inr u => u) = _; rw [he02]
          have he2_inl : ∃ q1 : Fin (P.numRoot + P.numChild), e.val.2 = .inl q1 := by
            cases he2c : e.val.2 with
            | inl q1 => exact ⟨q1, rfl⟩
            | inr u1 =>
              exfalso
              have hq_u : q = u1 := by change h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1) = _; rw [h0MapOf_inl1, he2c]
              have hU_q : q ∈ P.U := hq_u ▸ P.posH0_in_U e.val e.property u1 he2c
              rcases hpair with ⟨_, h1⟩ | ⟨h0, _⟩
              · exact hdisjU r0 hr0 _ (h1_eq ▸ (h1 ▸ hU_q))
              · exact hdisjU r0 hr0 _ (h0 ▸ hU_q)
          rcases he2_inl with ⟨q1, hq1⟩
          rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · have hp_eq : p = φ r (.inl e.val.1) := h0MapOf_inl0 _ _ _ _ _ _
            have hq_eq : q = φ r (.inl q1) := by change h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1) = _; rw [h0MapOf_inl1, hq1]
            have hrr : r = r0 := by by_contra hne; exact hpd r hr r0 hr0 hne _ _ (hp_eq.symm.trans h0.symm)
            subst hrr
            have he1 : e.val.1 = e0.1 := Sum.inl.inj ((φ r).injective (hp_eq.symm.trans h0.symm))
            have he2 : q1 = q0 := Sum.inl.inj ((φ r).injective (hq_eq.symm.trans (h1.symm.trans h1_eq)))
            have he_eq : e.val = e0 := Prod.ext he1 (by rw [hq1, he2, he02])
            exact hdisj.1 (he_eq ▸ e.property)
          · have hp_eq : p = φ r (.inl e.val.1) := h0MapOf_inl0 _ _ _ _ _ _
            have hq_eq : q = φ r (.inl q1) := by change h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1) = _; rw [h0MapOf_inl1, hq1]
            have hrr : r = r0 := by by_contra hne; exact hpd r hr r0 hr0 hne _ _ (hq_eq.symm.trans h0.symm)
            subst hrr
            have he1 : q1 = e0.1 := Sum.inl.inj ((φ r).injective (hq_eq.symm.trans h0.symm))
            have he2 : e.val.1 = q0 := Sum.inl.inj ((φ r).injective (hp_eq.symm.trans (h1.symm.trans h1_eq)))
            have he_eq : e.val = (q0, .inl e0.1) := Prod.ext he2 (by rw [hq1, he1])
            have h2 := hdisj.2; simp only [he02] at h2
            exact h2 (he_eq ▸ e.property)
      · -- Subcase A3: 1 ≤ |Tᶜ| ≤ 3*a
        have hTc_ne : Tᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTc_empty
        let Sout : Finset (Fin n) := (insert p (insert q Sint))ᶜ
        have hsep_out : ∀ u1 u2 : Fin n, u1 ∈ Sout → u2 ∉ Sout → G.Adj u1 u2 → u2 = p ∨ u2 = q := by
          intro u1 u2 hu1 hu2 hadj
          by_cases h2p : u2 = p
          · exact Or.inl h2p
          · by_cases h2q : u2 = q
            · exact Or.inr h2q
            · have h2S : u2 ∈ Sint := by
                by_contra hnot
                exact hu2 (Finset.mem_compl.mpr (by simp [h2p, h2q, hnot]))
              have h1_notS : u1 ∉ Sint := fun hm =>
                (Finset.mem_compl.mp hu1) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
              rcases hsep_in u2 u1 h2S h1_notS (G.symm.symm _ _ hadj) with rfl | rfl
              · exact ((Finset.mem_compl.mp hu1) (Finset.mem_insert_self _ _)).elim
              · exact ((Finset.mem_compl.mp hu1) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).elim
        by_cases hhas_out : ∃ y : Fin H0.v, fInt y ∈ Sout
        · rcases hhas_out with ⟨y, hy_out⟩
          have hw0_not_out : fInt w0 ∉ Sout := fun hm =>
            (Finset.mem_compl.mp hm) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨w0', Finset.mem_univ _, hw0.symm⟩)))
          have hw0_ne_p : fInt w0 ≠ p := fun h => hp_not (h ▸ Finset.mem_image.mpr ⟨w0', Finset.mem_univ _, hw0.symm⟩)
          have hw0_ne_q : fInt w0 ≠ q := fun h => hq_not (h ▸ Finset.mem_image.mpr ⟨w0', Finset.mem_univ _, hw0.symm⟩)
          have hp_not_out : p ∉ Sout := fun hm => (Finset.mem_compl.mp hm) (Finset.mem_insert_self _ _)
          have hq_not_out : q ∉ Sout := fun hm => (Finset.mem_compl.mp hm) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hfilt_le : (Finset.univ.filter (fun v : Fin H0.v => fInt v ∈ Sout)).card ≤ Tᶜ.card :=
            Finset.card_le_card fun v hv =>
              Finset.mem_compl.mpr fun hT =>
                (Finset.mem_compl.mp (Finset.mem_filter.mp hv).2)
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mp hT).2))
          rcases two_cut_no_short_entry_ex H0.rooted.interiorGraph G hcard_int
            H0.interior_two_connected fInt hfInt_adj Sout p q hp_not_out hq_not_out hsep_out
            y w0 hy_out hw0_not_out hw0_ne_p hw0_ne_q with ⟨path, hpath, _, hlen_le⟩
          have hp_out : ∀ r' (hr' : r' ∈ I) (e' : P.posH0) (w : Fin H0.v),
              p ≠ φ r' (.inr (.inr (e', w))) := by
            intro r' hr' e' w heq
            rw [show p = φ r (.inl e.val.1) from h0MapOf_inl0 _ _ _ _ _ _] at heq
            by_cases hrr : r = r'
            · subst hrr; cases (φ r).injective heq
            · exact hpd r hr r' hr' hrr _ _ heq
          have hq_out : ∀ r' (hr' : r' ∈ I) (e' : P.posH0) (w : Fin H0.v),
              q ≠ φ r' (.inr (.inr (e', w))) := by
            intro r' hr' e' w heq
            change h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1) = _ at heq
            rw [h0MapOf_inl1] at heq
            cases he2 : e.val.2 with
            | inl _ =>
              rw [he2] at heq
              by_cases hrr : r = r'
              · subst hrr; cases (φ r).injective heq
              · exact hpd r hr r' hr' hrr _ _ heq
            | inr u =>
              have heq' : u = φ r' (.inr (.inr (e', w))) := by simpa [he2] using heq
              exact hdisjU r' hr' _ (heq' ▸ P.posH0_in_U e.val e.property u he2)
          have hlen_3a : path.length ≤ 3 * a + 1 := by omega
          have hav := path_avoids_H0_int_of_short H1 H0 P E_U hEU_in_U I φ hdisjU hpd path hpath
            (by omega) hp_out hq_out
          have hgt := planted_H0_no_short_bypass H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e path hav
          omega
        · -- Every y ∈ Tᶜ maps into {p, q}!
          push Not at hhas_out
          have hTc_pq : ∀ y ∈ Tᶜ, fInt y = p ∨ fInt y = q := by
            intro y hy
            have hnotS : fInt y ∉ Sint := fun hm =>
              (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            have hmem : fInt y ∈ insert p (insert q Sint) := by
              by_contra hnot; exact hhas_out y (Finset.mem_compl.mpr hnot)
            simp only [Finset.mem_insert] at hmem
            rcases hmem with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact (hnotS h).elim
          rcases hTc_ne with ⟨y0, hy0⟩
          have hcyc_adj : ∀ y : Fin H0.v, ∃ u1 u2 : Fin H0.v, u1 ≠ u2 ∧
              H0.rooted.interiorGraph.Adj y u1 ∧ H0.rooted.interiorGraph.Adj y u2 := by
            intro y
            let u1 : Fin H0.v := ⟨(y.val + 1) % H0.v, Nat.mod_lt _ H0.hv_pos⟩
            let u2 : Fin H0.v := ⟨(y.val + H0.v - 1) % H0.v, Nat.mod_lt _ H0.hv_pos⟩
            have hlt := y.isLt
            have hne12 : u1 ≠ u2 := by
              intro h; have hv := congrArg Fin.val h
              change (y.val + 1) % H0.v = (y.val + H0.v - 1) % H0.v at hv
              by_cases h1 : y.val + 1 < H0.v
              · rw [Nat.mod_eq_of_lt h1] at hv
                by_cases h2 : y.val = 0
                · rw [h2, show 0 + H0.v - 1 = H0.v - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hv; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [show y.val + 1 = H0.v by omega, Nat.mod_self,
                    Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
            refine ⟨u1, u2, hne12, H0.interior_contains_cycle y u1 (Or.inl rfl),
              H0.interior_contains_cycle y u2 (Or.inr ?_)⟩
            change y.val = ((y.val + H0.v - 1) % H0.v + 1) % H0.v
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show y.val + H0.v - 1 + 1 = y.val + H0.v by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          have hno_pq : ¬G.Adj p q := by
            intro hadj
            have hgt := planted_H0_no_short_bypass H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e
              (.cons hadj .nil) (fun z hz r' hr' e' w' heq => by
                simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · rw [h0MapOf_inl0] at heq
                  by_cases hrr : r = r'
                  · subst hrr; cases (φ r).injective heq
                  · exact hpd r hr r' hr' hrr _ _ heq
                · change h0MapOf H1 H0 P (φ r) (hdisjU r hr) e (.inl 1) = _ at heq
                  rw [h0MapOf_inl1] at heq
                  cases he2 : e.val.2 with
                  | inl _ =>
                    rw [he2] at heq
                    by_cases hrr : r = r'
                    · subst hrr; cases (φ r).injective heq
                    · exact hpd r hr r' hr' hrr _ _ heq
                  | inr u =>
                    have heq' : u = φ r' (.inr (.inr (e', w'))) := by simpa [he2] using heq
                    exact hdisjU r' hr' _ (heq' ▸ P.posH0_in_U e.val e.property u he2))
            simp at hgt
          rcases hcyc_adj y0 with ⟨u1, u2, hne12, ha1, ha2⟩
          have hcontra_one : ∀ (u : Fin H0.v), H0.rooted.interiorGraph.Adj y0 u →
              fInt y0 = p → u ∈ T → fInt u = g0 (.inr H0.r1_nbr) := by
            intro u ha hp0 huT
            rcases Finset.mem_image.mp (Finset.mem_filter.mp huT).2 with ⟨wu, _, hwu⟩
            have hadj : G.Adj (g0 (.inr wu)) p := by rw [hwu, ← hp0]; exact hfInt_adj u y0 (H0.rooted.interiorGraph.symm.symm _ _ ha)
            rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e hadj with ⟨z2, hz2, hz2_eq⟩
            have hz2_0 : z2 = .inl 0 := g0.injective hz2_eq
            rw [hz2_0] at hz2
            rw [← hwu, Sum.inr.inj (H0.r1_unique_nbr (.inr wu) (H0.rooted.graph.symm.symm _ _ hz2))]
          have hcontra_two : ∀ (u : Fin H0.v), H0.rooted.interiorGraph.Adj y0 u →
              fInt y0 = q → u ∈ T → fInt u = g0 (.inr H0.r2_nbr) := by
            intro u ha hq0 huT
            rcases Finset.mem_image.mp (Finset.mem_filter.mp huT).2 with ⟨wu, _, hwu⟩
            have hadj : G.Adj (g0 (.inr wu)) q := by rw [hwu, ← hq0]; exact hfInt_adj u y0 (H0.rooted.interiorGraph.symm.symm _ _ ha)
            rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U I φ hdisjU hpd hr e hadj with ⟨z2, hz2, hz2_eq⟩
            have hz2_1 : z2 = .inl 1 := g0.injective hz2_eq
            rw [hz2_1] at hz2
            rw [← hwu, Sum.inr.inj (H0.r2_unique_nbr (.inr wu) (H0.rooted.graph.symm.symm _ _ hz2))]
          rcases hTc_pq y0 hy0 with hp0 | hq0
          · by_cases h1T : u1 ∈ T
            · by_cases h2T : u2 ∈ T
              · exact hne12 (fInt.injective ((hcontra_one u1 ha1 hp0 h1T).trans (hcontra_one u2 ha2 hp0 h2T).symm))
              · rcases hTc_pq u2 (Finset.mem_compl.mpr h2T) with h2p | h2q
                · exact G.loopless.irrefl (fInt y0) (by have h := hfInt_adj y0 u2 ha2; rwa [h2p, ← hp0] at h)
                · exact hno_pq (by have h := hfInt_adj y0 u2 ha2; rwa [hp0, h2q] at h)
            · rcases hTc_pq u1 (Finset.mem_compl.mpr h1T) with h1p | h1q
              · exact G.loopless.irrefl (fInt y0) (by have h := hfInt_adj y0 u1 ha1; rwa [h1p, ← hp0] at h)
              · exact hno_pq (by have h := hfInt_adj y0 u1 ha1; rwa [hp0, h1q] at h)
          · by_cases h1T : u1 ∈ T
            · by_cases h2T : u2 ∈ T
              · exact hne12 (fInt.injective ((hcontra_two u1 ha1 hq0 h1T).trans (hcontra_two u2 ha2 hq0 h2T).symm))
              · rcases hTc_pq u2 (Finset.mem_compl.mpr h2T) with h2p | h2q
                · exact hno_pq (G.symm.symm _ _ (by have h := hfInt_adj y0 u2 ha2; rwa [hq0, h2p] at h))
                · exact G.loopless.irrefl (fInt y0) (by have h := hfInt_adj y0 u2 ha2; rwa [h2q, ← hq0] at h)
            · rcases hTc_pq u1 (Finset.mem_compl.mpr h1T) with h1p | h1q
              · exact hno_pq (G.symm.symm _ _ (by have h := hfInt_adj y0 u1 ha1; rwa [hq0, h1p] at h))
              · exact G.loopless.irrefl (fInt y0) (by have h := hfInt_adj y0 u1 ha1; rwa [h1q, ← hq0] at h)
  · -- Case B: fInt avoids ALL planted H0-copy interiors; confine to a single H1-copy!
    push Not at hhit
    have hno_H0 : ∀ (r : ι) (hr : r ∈ I) (e : P.posH0) (z : Fin H0.v) (w : Fin H0.v),
        fInt z ≠ φ r (.inr (.inr (e, w))) := hhit
    have hnbr_adj : ∃ w0 : Fin H0.v, G.Adj (φ r0 (.inl e0.1)) (fInt w0) := by
      rcases hf_roots with ⟨h0, _⟩ | ⟨h1, _⟩
      · exact ⟨H0.r1_nbr, h0 ▸ hf_copy (.inl 0) (.inr H0.r1_nbr) H0.r1_adj⟩
      · exact ⟨H0.r2_nbr, h1 ▸ hf_copy (.inl 1) (.inr H0.r2_nbr) H0.r2_adj⟩
    rcases hnbr_adj with ⟨w_start, hadj_start⟩
    have hnbr_in_r0 : ∃ x0 : OmegaV H1 H0 P,
        fInt w_start = φ r0 x0 ∧ ∀ e w, x0 ≠ .inr (.inr (e, w)) := by
      rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U I φ hdisjU hadj_start with
        ⟨hU1, _⟩ | ⟨r', hr', c', hc'⟩ | ⟨r', hr', e', he'⟩
      · exact (hdisjU r0 hr0 _ hU1).elim
      · rcases Finset.mem_image.mp hc' with ⟨ed, _, hed⟩
        have hm1 : φ r0 (.inl e0.1) ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
        have hm2 : fInt w_start ∈ Sym2.map (h1MapOf H1 H0 P (φ r') c') ed := by rw [hed]; simp
        rcases Sym2.mem_map.mp hm1 with ⟨za, _, hza⟩
        rcases Sym2.mem_map.mp hm2 with ⟨zb, _, hzb⟩
        have hrr : r' = r0 := by
          by_contra hne
          cases za with
          | inl _ => rw [h1MapOf_inl] at hza; exact hpd r' hr' r0 hr0 hne _ _ hza
          | inr u =>
            by_cases hs : u = H1.special
            · subst hs; rw [h1MapOf_inr_spec] at hza; exact hpd r' hr' r0 hr0 hne _ _ hza
            · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hza; exact hpd r' hr' r0 hr0 hne _ _ hza
        subst hrr
        cases zb with
        | inl _ => rw [h1MapOf_inl] at hzb; exact ⟨.inl (P.parent c'), hzb.symm, fun _ _ h => by cases h⟩
        | inr u =>
          by_cases hs : u = H1.special
          · subst hs; rw [h1MapOf_inr_spec] at hzb; exact ⟨.inl (P.childIdx c'), hzb.symm, fun _ _ h => by cases h⟩
          · rw [h1MapOf_inr_ne H1 H0 P (φ r') c' hs] at hzb
            exact ⟨.inr (.inl (c', ⟨u, hs⟩)), hzb.symm, fun _ _ h => by cases h⟩
      · exfalso
        rcases Finset.mem_image.mp he' with ⟨ed, hed_m, hed⟩
        induction ed using Sym2.ind with
        | _ a1 b1 =>
          cases a1 with
          | inr w =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hed
            rcases hed with ⟨h1, _⟩ | ⟨h2, _⟩
            · by_cases hrr : r' = r0
              · subst hrr; cases (φ r').injective h1
              · exact hpd r' hr' r0 hr0 hrr _ _ h1
            · exact hno_H0 r' hr' e' w_start w h2.symm
          | inl _ =>
            cases b1 with
            | inr w =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hed
              rcases hed with ⟨_, h2⟩ | ⟨_, h1⟩
              · exact hno_H0 r' hr' e' w_start w h2.symm
              · by_cases hrr : r' = r0
                · subst hrr; cases (φ r').injective h1
                · exact hpd r' hr' r0 hr0 hrr _ _ h1
            | inl _ => exact H0.rooted.no_root_edge _ _ (H0.rooted.graph.mem_edgeFinset.mp hed_m)
    rcases two_conn_in_single_H1 H1 H0 P E_U hEU_in_U I φ hdisjU hpd
      H0.rooted.interiorGraph hcard_int H0.interior_two_connected r0 hr0 fInt hfInt_adj hno_H0
      w_start hnbr_in_r0 with ⟨c, hrg⟩
    have hcard_le : Fintype.card (Fin H0.v) ≤ Fintype.card (Fin 1 ⊕ Fin H1.v) := by
      have hsub : Finset.univ.image fInt ⊆ Finset.univ.image (h1MapOf H1 H0 P (φ r0) c) := by
        intro u hu; rcases Finset.mem_image.mp hu with ⟨w, _, rfl⟩
        rcases hrg w with ⟨z, hz⟩; exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩
      calc Fintype.card (Fin H0.v)
          = (Finset.univ.image fInt).card := by
            rw [Finset.card_image_of_injective _ fInt.injective, Finset.card_univ]
        _ ≤ (Finset.univ.image (h1MapOf H1 H0 P (φ r0) c)).card := Finset.card_le_card hsub
        _ = Fintype.card (Fin 1 ⊕ Fin H1.v) := by
            rw [Finset.card_image_of_injective _ (h1MapOf H1 H0 P (φ r0) c).injective, Finset.card_univ]
    simp only [Fintype.card_fin, Fintype.card_sum] at hcard_le
    have := H0.v_gt
    omega

/-- Adding any edge set C disjoint from range (φ r0) does not affect edges incident to range (φ r0). -/
private lemma adj_iff_add_disjoint_edges {a b n : ℕ} {ι : Type*} [DecidableEq ι]
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n)))
    (I : Finset ι) (φ : ι → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ I, ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U)
    (r0 : ι) (C : Finset (Sym2 (Fin n)))
    (hC_disj : ∀ e ∈ C, ∀ w ∈ e, ∀ z : OmegaV H1 H0 P, w ≠ φ r0 z)
    {u w : Fin n} (hu : u ∈ Set.range (φ r0)) :
    (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU ∪ C)).Adj u w ↔
    (mkGraph (plantedEdges H1 H0 P E_U I φ hdisjU)).Adj u w := by
  simp only [mkGraph_adj, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h2, hne⟩
    · exact ⟨h1, hne⟩
    · rcases hu with ⟨z, rfl⟩
      exact (hC_disj s(φ r0 z, w) h2 (φ r0 z) (Sym2.mem_mk_left _ _) z rfl).elim
  · rintro ⟨h1, hne⟩
    exact ⟨Or.inl h1, hne⟩

/-- Lift any walk in G' = G ∪ C staying inside Sint ∪ {p, q} (with Sint ∪ {p} ⊆ range (φ r0))
to a walk in G with the exact same length and support. -/
private lemma walk_lift_to_planted {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {R S : Set (Fin n)} {q : Fin n}
    (hiff : ∀ u w : Fin n, u ∈ R → (G'.Adj u w ↔ G.Adj u w))
    (hSR : S ⊆ R)
    {u1 u2 : Fin n} (pw : G'.Walk u1 u2)
    (hsup : ∀ z ∈ pw.support, z ∈ S ∨ z = q) :
    ∃ pw' : G.Walk u1 u2, pw'.length = pw.length ∧ pw'.support = pw.support := by
  induction pw with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons a1 a2 a3 hadj pw' ih =>
    have ha1 := hsup a1 List.mem_cons_self
    have ha2 := hsup a2 (List.mem_cons_of_mem _ pw'.start_mem_support)
    have hadjG : G.Adj a1 a2 := by
      rcases ha1 with h1 | h1
      · exact (hiff a1 a2 (hSR h1)).mp hadj
      · rcases ha2 with h2 | h2
        · exact G.symm.symm _ _ ((hiff a2 a1 (hSR h2)).mp (G'.symm.symm _ _ hadj))
        · exact (G'.loopless.irrefl q (by have h := hadj; rwa [h1, h2] at h)).elim
    rcases ih (fun z hz => hsup z (List.mem_cons_of_mem _ hz)) with ⟨pwG, hlen, hsp⟩
    exact ⟨.cons hadjG pwG, by simp [hlen], by simp [hsp]⟩

/-- Any edge of G' touching a vertex of range (φ r0) that is NOT in any H0-interior of block r0
must connect two vertices of range (φ r0) (provided r0 is the only block, or C is disjoint from
range (φ r0) and I = {r0}). -/
private lemma planted_singleton_step_in_range {a b n : ℕ}
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (φ : Unit → OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ r ∈ ({()} : Finset Unit), ∀ z : OmegaV H1 H0 P, φ r z ∉ P.U)
    {u1 u2 : Fin n}
    (hadj : (mkGraph (plantedEdges H1 H0 P E_U {()} φ hdisjU)).Adj u1 u2)
    (h1 : u1 ∈ Set.range (φ ()))
    (h1_noH0 : ∀ e : P.posH0, ∀ w : Fin H0.v, u1 ≠ φ () (.inr (.inr (e, w))))
    (h2_noH0 : ∀ e : P.posH0, ∀ w : Fin H0.v, u2 ≠ φ () (.inr (.inr (e, w)))) :
    u2 ∈ Set.range (φ ()) := by
  rcases plantedEdges_adj_cases H1 H0 P E_U hEU_in_U {()} φ hdisjU hadj with
    ⟨hU1, _⟩ | ⟨r', hr', c', hc'⟩ | ⟨r', hr', e', he'⟩
  · rcases h1 with ⟨z, rfl⟩; exact (hdisjU () (by simp) z hU1).elim
  · have hr_eq : r' = () := Finset.mem_singleton.mp hr'
    subst hr_eq
    rcases Finset.mem_image.mp hc' with ⟨ed, _, hed⟩
    have hm2 : u2 ∈ Sym2.map (h1MapOf H1 H0 P (φ ()) c') ed := by rw [hed]; exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_map.mp hm2 with ⟨zb, _, hzb⟩
    cases zb with
    | inl _ => rw [h1MapOf_inl] at hzb; exact ⟨.inl (P.parent c'), hzb⟩
    | inr u =>
      by_cases hs : u = H1.special
      · subst hs; rw [h1MapOf_inr_spec] at hzb; exact ⟨.inl (P.childIdx c'), hzb⟩
      · rw [h1MapOf_inr_ne H1 H0 P (φ ()) c' hs] at hzb; exact ⟨.inr (.inl (c', ⟨u, hs⟩)), hzb⟩
  · exfalso
    have hr_eq : r' = () := Finset.mem_singleton.mp hr'
    subst hr_eq
    rcases Finset.mem_image.mp he' with ⟨ed, hed_m, hed⟩
    induction ed using Sym2.ind with
    | _ a1 b1 =>
      cases a1 with
      | inr w =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hed
        rcases hed with ⟨h1', _⟩ | ⟨h2', _⟩
        · exact h1_noH0 e' w h1'.symm
        · exact h2_noH0 e' w h2'.symm
      | inl _ =>
        cases b1 with
        | inr w =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hed
          rcases hed with ⟨_, h2'⟩ | ⟨_, h1'⟩
          · exact h2_noH0 e' w h2'.symm
          · exact h1_noH0 e' w h1'.symm
        | inl _ => exact H0.rooted.no_root_edge _ _ (H0.rooted.graph.mem_edgeFinset.mp hed_m)

/-- H1-isolation with arbitrary extra edges C disjoint from range (φ r0). -/
private lemma iso_H1_planted_with_extra {a b n : ℕ}
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (φ : OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U)
    (C : Finset (Sym2 (Fin n)))
    (hC_disj : ∀ e ∈ C, ∀ w ∈ e, ∀ z : OmegaV H1 H0 P, w ≠ φ z)
    (x0 : Fin (P.numRoot + P.numChild))
    (f : Fin 1 ⊕ Fin H1.v ↪ Fin n)
    (hf_copy : IsCopyH1 H1 (mkGraph (plantedEdges H1 H0 P E_U {()} (fun _ => φ) (fun _ _ z => hdisjU z) ∪ C)) f)
    (hf_root : f (.inl 0) = φ (.inl x0)) :
    ∃ c : Fin P.numChild, P.parent c = x0 ∧ f (.inr H1.special) = φ (.inl (P.childIdx c)) := by
  classical
  let φs : Unit → OmegaV H1 H0 P ↪ Fin n := fun _ => φ
  let hds : ∀ r ∈ ({()} : Finset Unit), ∀ z : OmegaV H1 H0 P, φs r z ∉ P.U := fun _ _ z => hdisjU z
  let G := mkGraph (plantedEdges H1 H0 P E_U {()} φs hds)
  let G' := mkGraph (plantedEdges H1 H0 P E_U {()} φs hds ∪ C)
  have hpd : ∀ r1 ∈ ({()} : Finset Unit), ∀ r2 ∈ ({()} : Finset Unit), r1 ≠ r2 →
      ∀ z1 z2 : OmegaV H1 H0 P, φs r1 z1 ≠ φs r2 z2 := fun r1 h1 r2 h2 hne =>
    absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) hne
  have hiff : ∀ u w : Fin n, u ∈ Set.range φ → (G'.Adj u w ↔ G.Adj u w) := fun u w hu =>
    adj_iff_add_disjoint_edges H1 H0 P E_U {()} φs hds () C hC_disj hu
  have hcard_H1 : 3 ≤ Fintype.card (Fin 1 ⊕ Fin H1.v) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    by_contra hlt; push Not at hlt
    have hv1 : H1.v = 1 := by have := H1.hv_pos; omega
    have hdg := H1.deg_ge_two (.inl 0)
    have hsub : Finset.univ.filter (fun z => H1.rooted.graph.Adj (.inl 0) z) ⊆ {.inr ⟨0, by omega⟩} := by
      intro z hz; cases z with
      | inl i =>
        have : i = 0 := Subsingleton.elim i 0; subst this
        exact (H1.rooted.no_root_edge 0 0 (Finset.mem_filter.mp hz).2).elim
      | inr u => simp [show u = ⟨0, by omega⟩ from Fin.ext (by have := u.isLt; omega)]
    have hle1 : (Finset.univ.filter (fun z => H1.rooted.graph.Adj (.inl 0) z)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    omega
  have hno_H0 : ∀ (e : P.posH0) (z : Fin 1 ⊕ Fin H1.v) (w : Fin H0.v),
      f z ≠ φ (.inr (.inr (e, w))) := by
    intro e z w heq
    let g0 := h0MapOf H1 H0 P φ hdisjU e
    let Sint : Finset (Fin n) := Finset.univ.image (fun w0 : Fin H0.v => g0 (.inr w0))
    let p : Fin n := g0 (.inl 0)
    let q : Fin n := g0 (.inl 1)
    have hSint_rg : ∀ u ∈ Sint, u ∈ Set.range φ := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨w0, _, rfl⟩
      exact ⟨.inr (.inr (e, w0)), (h0MapOf_inr H1 H0 P φ hdisjU e w0).symm⟩
    have hp_rg : p ∈ Set.range φ := ⟨.inl e.val.1, (h0MapOf_inl0 H1 H0 P φ hdisjU e).symm⟩
    have hp_not : p ∉ Sint := fun hm => by rcases Finset.mem_image.mp hm with ⟨_, _, hw⟩; cases g0.injective hw
    have hq_not : q ∉ Sint := fun hm => by rcases Finset.mem_image.mp hm with ⟨_, _, hw⟩; cases g0.injective hw
    have hsep : ∀ u1 u2 : Fin n, u1 ∈ Sint → u2 ∉ Sint → G'.Adj u1 u2 → u2 = p ∨ u2 = q := by
      intro u1 u2 hu1 hu2 hadj
      have hadjG := (hiff u1 u2 (hSint_rg u1 hu1)).mp hadj
      rcases Finset.mem_image.mp hu1 with ⟨w1, _, rfl⟩
      rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e hadjG with ⟨z2, _, hz2⟩
      cases z2 with
      | inl i => fin_cases i; exact Or.inl hz2.symm; exact Or.inr hz2.symm
      | inr w2 => exact (hu2 (Finset.mem_image.mpr ⟨w2, Finset.mem_univ _, hz2⟩)).elim
    have hy_not : f (.inl 0) ∉ Sint := by
      rw [hf_root]; intro hm; rcases Finset.mem_image.mp hm with ⟨_, _, hw⟩; cases φ.injective hw
    have hdist_H0 : ∀ (path : G'.Walk p q), path.IsPath →
        (∀ u ∈ path.support, u ∈ Sint ∨ u = p ∨ u = q) →
        Fintype.card (Fin 1 ⊕ Fin H1.v) ≤ path.length := by
      intro path _ hsup
      have hSR : (↑Sint ∪ {p} : Set (Fin n)) ⊆ Set.range φ := by
        rintro u (hu | rfl); exact hSint_rg u hu; exact hp_rg
      rcases walk_lift_to_planted hiff hSR path
        (fun u hu => by rcases hsup u hu with hS | rfl | rfl; exact Or.inl (Or.inl hS); exact Or.inl (Or.inr rfl); exact Or.inr rfl)
        with ⟨pathG, hlen, hsp⟩
      have hgt := planted_H0_dist_gt H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e pathG
        (fun u hu => by rcases hsup u (hsp ▸ hu) with hS | h1 | h2
                        · rcases Finset.mem_image.mp hS with ⟨w0, _, hw0⟩; exact Or.inl ⟨w0, hw0.symm⟩
                        · exact Or.inr (Or.inl h1)
                        · exact Or.inr (Or.inr h2))
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    by_cases hyp : f (.inl 0) = p
    · let u0 := g0 (.inr H0.r1_nbr)
      let Sint' := Sint.erase u0
      have hsep' : ∀ a1 a2 : Fin n, a1 ∈ Sint' → a2 ∉ Sint' → G'.Adj a1 a2 → a2 = u0 ∨ a2 = q := by
        intro a1 a2 ha1 ha2 hadj
        by_cases h2u : a2 = u0
        · exact Or.inl h2u
        · have ha2_not : a2 ∉ Sint := fun hm => ha2 (Finset.mem_erase.mpr ⟨h2u, hm⟩)
          rcases hsep a1 a2 (Finset.erase_subset _ _ ha1) ha2_not hadj with rfl | rfl
          · have hadjG := (hiff a1 p (hSint_rg a1 (Finset.erase_subset _ _ ha1))).mp hadj
            rcases Finset.mem_image.mp (Finset.erase_subset _ _ ha1) with ⟨w1, _, hw1⟩
            rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e (hw1 ▸ hadjG) with
              ⟨z2, hz2, hz2_eq⟩
            have hz2_0 : z2 = .inl 0 := g0.injective hz2_eq
            rw [hz2_0] at hz2
            have hw1_eq := Sum.inr.inj (H0.r1_unique_nbr (.inr w1) (H0.rooted.graph.symm.symm _ _ hz2))
            exact ((Finset.mem_erase.mp ha1).1 (hw1.symm.trans (by rw [hw1_eq]))).elim
          · exact Or.inr rfl
      have hex_in' : ∃ x' : Fin 1 ⊕ Fin H1.v, f x' ∈ Sint' := by
        by_cases hzu : f z = u0
        · have hdeg := H1.deg_ge_two z
          have hne_p : ∃ w' : Fin 1 ⊕ Fin H1.v, H1.rooted.graph.Adj z w' ∧ f w' ≠ p := by
            by_contra hall; push Not at hall
            have hle1 : (Finset.univ.filter fun w' => H1.rooted.graph.Adj z w').card ≤ 1 :=
              Finset.card_le_one.mpr fun w1 h1 w2 h2 =>
                f.injective ((hall w1 (Finset.mem_filter.mp h1).2).trans (hall w2 (Finset.mem_filter.mp h2).2).symm)
            omega
          rcases hne_p with ⟨w', hzw', hfw'p⟩
          have hadj_w : G'.Adj u0 (f w') := hzu ▸ hf_copy z w' hzw'
          have hadj_wG : G.Adj u0 (f w') :=
            (hiff u0 (f w') ⟨.inr (.inr (e, H0.r1_nbr)), (h0MapOf_inr H1 H0 P φ hdisjU e H0.r1_nbr).symm⟩).mp hadj_w
          rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e hadj_wG with
            ⟨z2, hz2, hz2_eq⟩
          cases z2 with
          | inl i =>
            fin_cases i
            · exact (hfw'p hz2_eq.symm).elim
            · let hpq : H0.rooted.graph.Walk (.inl 0) (.inl 1) := .cons H0.r1_adj (.cons hz2 .nil)
              have hgt := H0.dist_gt hpq; change H1.v + 3 * a + 20 < 2 at hgt; omega
          | inr w2 =>
            refine ⟨w', Finset.mem_erase.mpr ⟨fun heq' => ?_, Finset.mem_image.mpr ⟨w2, Finset.mem_univ _, hz2_eq⟩⟩⟩
            exact G'.loopless.irrefl u0 (by rw [heq'] at hadj_w; exact hadj_w)
        · exact ⟨z, Finset.mem_erase.mpr ⟨hzu, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, heq.symm⟩⟩⟩
      rcases hex_in' with ⟨x', hx'⟩
      have hdist' : ∀ (path : G'.Walk u0 q), path.IsPath →
          (∀ u ∈ path.support, u ∈ Sint' ∨ u = u0 ∨ u = q) →
          Fintype.card (Fin 1 ⊕ Fin H1.v) ≤ path.length := by
        intro path _ hsup'
        rcases walk_lift_to_planted hiff (fun u hu => hSint_rg u hu) path
          (fun u hu => by rcases hsup' u hu with hS | rfl | rfl
                          · exact Or.inl (Finset.erase_subset _ _ hS)
                          · exact Or.inl (Finset.mem_image.mpr ⟨H0.r1_nbr, Finset.mem_univ _, rfl⟩)
                          · exact Or.inr rfl) with ⟨pathG, hlen, hsp⟩
        have hpu0 : G.Adj p u0 := by
          rw [mkGraph_adj]; refine ⟨?_, fun h => by cases g0.injective h⟩
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨(), by simp, ?_⟩
          rw [dif_pos (by simp)]; apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, ?_⟩
          exact Finset.mem_image.mpr ⟨s(.inl 0, .inr H0.r1_nbr),
            H0.rooted.graph.mem_edgeFinset.mpr H0.r1_adj, rfl⟩
        let full : G.Walk p q := .cons hpu0 pathG
        have hgt := planted_H0_dist_gt H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e full
          (fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact Or.inr (Or.inl rfl)
            · rcases hsup' u (hsp ▸ hu') with hS | h1 | h2
              · rcases Finset.mem_image.mp (Finset.erase_subset _ _ hS) with ⟨w0, _, hw0⟩
                exact Or.inl ⟨w0, hw0.symm⟩
              · exact Or.inl ⟨H0.r1_nbr, h1⟩
              · exact Or.inr (Or.inr h2))
        simp only [full, SimpleGraph.Walk.length_cons, Fintype.card_sum, Fintype.card_fin] at hgt ⊢; omega
      exact two_cut_no_short_entry H1.rooted.graph G' hcard_H1 H1.two_connected f hf_copy
        Sint' u0 q (Finset.notMem_erase _ _) (fun hm => hq_not (Finset.erase_subset _ _ hm))
        hsep' hdist' x' (.inl 0) hx' (fun hm => hp_not (hyp ▸ Finset.erase_subset _ _ hm))
        (by rw [hyp]; intro h; cases g0.injective h) (by rw [hyp]; intro h; cases g0.injective h)
    · by_cases hyq : f (.inl 0) = q
      · let u1 := g0 (.inr H0.r2_nbr)
        let Sint' := Sint.erase u1
        have hsep' : ∀ a1 a2 : Fin n, a1 ∈ Sint' → a2 ∉ Sint' → G'.Adj a1 a2 → a2 = p ∨ a2 = u1 := by
          intro a1 a2 ha1 ha2 hadj
          by_cases h2u : a2 = u1
          · exact Or.inr h2u
          · have ha2_not : a2 ∉ Sint := fun hm => ha2 (Finset.mem_erase.mpr ⟨h2u, hm⟩)
            rcases hsep a1 a2 (Finset.erase_subset _ _ ha1) ha2_not hadj with rfl | rfl
            · exact Or.inl rfl
            · have hadjG := (hiff a1 q (hSint_rg a1 (Finset.erase_subset _ _ ha1))).mp hadj
              rcases Finset.mem_image.mp (Finset.erase_subset _ _ ha1) with ⟨w1, _, hw1⟩
              rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e (hw1 ▸ hadjG) with
                ⟨z2, hz2, hz2_eq⟩
              have hz2_1 : z2 = .inl 1 := g0.injective hz2_eq
              rw [hz2_1] at hz2
              have hw1_eq := Sum.inr.inj (H0.r2_unique_nbr (.inr w1) (H0.rooted.graph.symm.symm _ _ hz2))
              exact ((Finset.mem_erase.mp ha1).1 (hw1.symm.trans (by rw [hw1_eq]))).elim
        have hex_in' : ∃ x' : Fin 1 ⊕ Fin H1.v, f x' ∈ Sint' := by
          by_cases hzu : f z = u1
          · have hdeg := H1.deg_ge_two z
            have hne_q : ∃ w' : Fin 1 ⊕ Fin H1.v, H1.rooted.graph.Adj z w' ∧ f w' ≠ q := by
              by_contra hall; push Not at hall
              have hle1 : (Finset.univ.filter fun w' => H1.rooted.graph.Adj z w').card ≤ 1 :=
                Finset.card_le_one.mpr fun w1 h1 w2 h2 =>
                  f.injective ((hall w1 (Finset.mem_filter.mp h1).2).trans (hall w2 (Finset.mem_filter.mp h2).2).symm)
              omega
            rcases hne_q with ⟨w', hzw', hfw'q⟩
            have hadj_w : G'.Adj u1 (f w') := hzu ▸ hf_copy z w' hzw'
            have hadj_wG : G.Adj u1 (f w') :=
              (hiff u1 (f w') ⟨.inr (.inr (e, H0.r2_nbr)), (h0MapOf_inr H1 H0 P φ hdisjU e H0.r2_nbr).symm⟩).mp hadj_w
            rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e hadj_wG with
              ⟨z2, hz2, hz2_eq⟩
            cases z2 with
            | inl i =>
              fin_cases i
              · let hpq : H0.rooted.graph.Walk (.inl 0) (.inl 1) :=
                  .cons (H0.rooted.graph.symm.symm _ _ hz2) (.cons (H0.rooted.graph.symm.symm _ _ H0.r2_adj) .nil)
                have hgt := H0.dist_gt hpq; change H1.v + 3 * a + 20 < 2 at hgt; omega
              · exact (hfw'q hz2_eq.symm).elim
            | inr w2 =>
              refine ⟨w', Finset.mem_erase.mpr ⟨fun heq' => ?_, Finset.mem_image.mpr ⟨w2, Finset.mem_univ _, hz2_eq⟩⟩⟩
              exact G'.loopless.irrefl u1 (by rw [heq'] at hadj_w; exact hadj_w)
          · exact ⟨z, Finset.mem_erase.mpr ⟨hzu, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, heq.symm⟩⟩⟩
        rcases hex_in' with ⟨x', hx'⟩
        have hdist' : ∀ (path : G'.Walk p u1), path.IsPath →
            (∀ u ∈ path.support, u ∈ Sint' ∨ u = p ∨ u = u1) →
            Fintype.card (Fin 1 ⊕ Fin H1.v) ≤ path.length := by
          intro path _ hsup'
          have hSR : (↑Sint' ∪ {p} : Set (Fin n)) ⊆ Set.range φ := by
            rintro u (hu | rfl); exact hSint_rg u (Finset.erase_subset _ _ hu); exact hp_rg
          rcases walk_lift_to_planted hiff hSR path
            (fun u hu => by rcases hsup' u hu with hS | rfl | rfl
                            · exact Or.inl (Or.inl hS)
                            · exact Or.inl (Or.inr rfl)
                            · exact Or.inr rfl) with ⟨pathG, hlen, hsp⟩
          have hu1q : G.Adj u1 q := by
            rw [mkGraph_adj]; refine ⟨?_, fun h => by cases g0.injective h⟩
            apply Finset.mem_union_right
            refine Finset.mem_biUnion.mpr ⟨(), by simp, ?_⟩
            rw [dif_pos (by simp)]; apply Finset.mem_union_right
            refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, ?_⟩
            exact Finset.mem_image.mpr ⟨s(.inr H0.r2_nbr, .inl 1),
              H0.rooted.graph.mem_edgeFinset.mpr (H0.rooted.graph.symm.symm _ _ H0.r2_adj), rfl⟩
          let full : G.Walk p q := pathG.append (.cons hu1q .nil)
          have hgt := planted_H0_dist_gt H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e full
            (fun u hu => by
              rw [SimpleGraph.Walk.support_append] at hu
              rcases List.mem_append.mp hu with hL | hR
              · rcases hsup' u (hsp ▸ hL) with hS | h1 | h2
                · rcases Finset.mem_image.mp (Finset.erase_subset _ _ hS) with ⟨w0, _, hw0⟩
                  exact Or.inl ⟨w0, hw0.symm⟩
                · exact Or.inr (Or.inl h1)
                · exact Or.inl ⟨H0.r2_nbr, h2⟩
              · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
                  List.mem_cons, List.not_mem_nil, or_false] at hR
                exact Or.inr (Or.inr hR))
          simp only [full, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil, Fintype.card_sum, Fintype.card_fin] at hgt ⊢; omega
        exact two_cut_no_short_entry H1.rooted.graph G' hcard_H1 H1.two_connected f hf_copy
          Sint' p u1 (fun hm => hp_not (Finset.erase_subset _ _ hm)) (Finset.notMem_erase _ _)
          hsep' hdist' x' (.inl 0) hx' (fun hm => hq_not (hyq ▸ Finset.erase_subset _ _ hm))
          (by rw [hyq]; intro h; cases g0.injective h) (by rw [hyq]; intro h; cases g0.injective h)
      · exact two_cut_no_short_entry H1.rooted.graph G' hcard_H1 H1.two_connected f hf_copy
          Sint p q hp_not hq_not hsep hdist_H0
          z (.inl 0) (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, heq.symm⟩) hy_not hyp hyq
  have hin_rg : ∀ z : Fin 1 ⊕ Fin H1.v, f z ∈ Set.range φ := by
    have hreach : ∀ z : Fin 1 ⊕ Fin H1.v, H1.rooted.graph.Reachable (.inl 0) z := by
      intro z; by_cases hz : z = .inl 0
      · subst hz; exact SimpleGraph.Reachable.refl _
      · have hlt : ({.inl 0, z} : Finset (Fin 1 ⊕ Fin H1.v)).card < (Finset.univ : Finset (Fin 1 ⊕ Fin H1.v)).card := by
          calc ({.inl 0, z} : Finset _).card ≤ 2 := Finset.card_le_two
            _ < Fintype.card _ := hcard_H1
        obtain ⟨w0, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        exact ⟨(Classical.choice ((H1.two_connected w0).preconnected ⟨.inl 0, fun h => hm.1 h.symm⟩ ⟨z, fun h => hm.2 h.symm⟩)).map
          (⟨Subtype.val, fun h => h⟩ : H1.rooted.graph.induce {u | u ≠ w0} →g H1.rooted.graph)⟩
    have hstep : ∀ {z1 z2 : Fin 1 ⊕ Fin H1.v} (pw : H1.rooted.graph.Walk z1 z2),
        f z1 ∈ Set.range φ → f z2 ∈ Set.range φ := by
      intro z1 z2 pw; induction pw with
      | nil => exact id
      | @cons s1 s2 _ hadj _ ih =>
        intro hs1; apply ih
        have hadjG := (hiff (f s1) (f s2) hs1).mp (hf_copy s1 s2 hadj)
        exact planted_singleton_step_in_range H1 H0 P E_U hEU_in_U φs hds hadjG hs1
          (fun e w => hno_H0 e s1 w) (fun e w => hno_H0 e s2 w)
    intro z; rcases hreach z with ⟨pw⟩; exact hstep pw ⟨.inl x0, hf_root.symm⟩
  have hf_G : IsCopyH1 H1 G f := fun z1 z2 h => (hiff (f z1) (f z2) (hin_rg z1)).mp (hf_copy z1 z2 h)
  exact iso_H1_planted H1 H0 P E_U hEU_in_U {()} φs hds hpd () (by simp) x0 f hf_G hf_root

/-- H0-isolation (both orientations) with arbitrary extra edges C disjoint from range (φ). -/
private lemma iso_H0_planted_with_extra {a b n : ℕ}
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (φ : OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U)
    (C : Finset (Sym2 (Fin n)))
    (hC_disj : ∀ e ∈ C, ∀ w ∈ e, ∀ z : OmegaV H1 H0 P, w ≠ φ z)
    (e0 : Fin (P.numRoot + P.numChild) × (Fin (P.numRoot + P.numChild) ⊕ Fin n))
    (he0 : e0 ∈ P.forbH0)
    (f : Fin 2 ⊕ Fin H0.v ↪ Fin n)
    (hf_copy : IsCopyH0 H0 (mkGraph (plantedEdges H1 H0 P E_U {()} (fun _ => φ) (fun _ _ z => hdisjU z) ∪ C)) f)
    (hf_roots :
      (f (.inl 0) = φ (.inl e0.1) ∧ f (.inl 1) = (match e0.2 with | .inl q => φ (.inl q) | .inr u => u)) ∨
      (f (.inl 1) = φ (.inl e0.1) ∧ f (.inl 0) = (match e0.2 with | .inl q => φ (.inl q) | .inr u => u))) :
    False := by
  classical
  let φs : Unit → OmegaV H1 H0 P ↪ Fin n := fun _ => φ
  let hds : ∀ r ∈ ({()} : Finset Unit), ∀ z : OmegaV H1 H0 P, φs r z ∉ P.U := fun _ _ z => hdisjU z
  let G := mkGraph (plantedEdges H1 H0 P E_U {()} φs hds)
  let G' := mkGraph (plantedEdges H1 H0 P E_U {()} φs hds ∪ C)
  have hpd : ∀ r1 ∈ ({()} : Finset Unit), ∀ r2 ∈ ({()} : Finset Unit), r1 ≠ r2 →
      ∀ z1 z2 : OmegaV H1 H0 P, φs r1 z1 ≠ φs r2 z2 := fun r1 h1 r2 h2 hne =>
    absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) hne
  have hiff : ∀ u w : Fin n, u ∈ Set.range φ → (G'.Adj u w ↔ G.Adj u w) := fun u w hu =>
    adj_iff_add_disjoint_edges H1 H0 P E_U {()} φs hds () C hC_disj hu
  let tgt : Fin n := match e0.2 with | .inl q => φ (.inl q) | .inr u => u
  let fInt : Fin H0.v ↪ Fin n := ⟨fun w => f (.inr w), fun w1 w2 h => Sum.inr.inj (f.injective h)⟩
  have hfInt_adj : ∀ w1 w2 : Fin H0.v, H0.rooted.interiorGraph.Adj w1 w2 → G'.Adj (fInt w1) (fInt w2) :=
    fun w1 w2 h => hf_copy (.inr w1) (.inr w2) h
  have hv_gt_3a : 3 * a + 18 < H0.v := by
    obtain ⟨pw⟩ := H0.interior_conn.preconnected H0.r1_nbr H0.r2_nbr
    let pp := pw.toPath
    have hcard_le : pp.val.support.length ≤ H0.v := by simpa using pp.property.support_nodup.length_le_card
    have hlen_lt : pp.val.length < H0.v := by have := pp.val.length_support; omega
    let pwG : H0.rooted.graph.Walk (.inl 0) (.inl 1) :=
      .cons H0.r1_adj ((pp.val.map ⟨Sum.inr, fun h => h⟩).append (.cons (H0.rooted.graph.symm.symm _ _ H0.r2_adj) .nil))
    have hgt := H0.dist_gt pwG
    have hlen_pwG : pwG.length = pp.val.length + 2 := by simp [pwG, SimpleGraph.Walk.length_append]
    omega
  have hcard_int : 3 ≤ Fintype.card (Fin H0.v) := by rw [Fintype.card_fin]; omega
  by_cases hhit : ∃ (e : P.posH0) (w0 w0' : Fin H0.v), fInt w0 = φ (.inr (.inr (e, w0')))
  · rcases hhit with ⟨e, w0, w0', hw0⟩
    let g0 := h0MapOf H1 H0 P φ hdisjU e
    let Sint : Finset (Fin n) := Finset.univ.image (fun w : Fin H0.v => g0 (.inr w))
    let p : Fin n := g0 (.inl 0)
    let q : Fin n := g0 (.inl 1)
    let T : Finset (Fin H0.v) := Finset.univ.filter (fun w => fInt w ∈ Sint)
    have hSint_rg : ∀ u ∈ Sint, u ∈ Set.range φ := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨w, _, rfl⟩
      exact ⟨.inr (.inr (e, w)), (h0MapOf_inr H1 H0 P φ hdisjU e w).symm⟩
    have hp_rg : p ∈ Set.range φ := ⟨.inl e.val.1, (h0MapOf_inl0 H1 H0 P φ hdisjU e).symm⟩
    have hp_not : p ∉ Sint := fun hm => by rcases Finset.mem_image.mp hm with ⟨_, _, hw⟩; cases g0.injective hw
    have hq_not : q ∉ Sint := fun hm => by rcases Finset.mem_image.mp hm with ⟨_, _, hw⟩; cases g0.injective hw
    have hsep_in : ∀ u1 u2 : Fin n, u1 ∈ Sint → u2 ∉ Sint → G'.Adj u1 u2 → u2 = p ∨ u2 = q := by
      intro u1 u2 hu1 hu2 hadj
      have hadjG := (hiff u1 u2 (hSint_rg u1 hu1)).mp hadj
      rcases Finset.mem_image.mp hu1 with ⟨w1, _, rfl⟩
      rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e hadjG with ⟨z2, _, hz2⟩
      cases z2 with
      | inl i => fin_cases i; exact Or.inl hz2.symm; exact Or.inr hz2.symm
      | inr w2 => exact (hu2 (Finset.mem_image.mpr ⟨w2, Finset.mem_univ _, hz2⟩)).elim
    have hcut_le : (Finset.univ.filter fun pr : Fin H0.v × Fin H0.v =>
        pr.1 ∈ T ∧ pr.2 ∈ Tᶜ ∧ H0.rooted.interiorGraph.Adj pr.1 pr.2).card ≤ 2 := by
      let cutS := Finset.univ.filter fun pr : Fin H0.v × Fin H0.v =>
        pr.1 ∈ T ∧ pr.2 ∈ Tᶜ ∧ H0.rooted.interiorGraph.Adj pr.1 pr.2
      have huniq : ∀ (rIdx : Fin 2) (tNode : Fin n) (rNbr : Fin H0.v)
          (ht : tNode = g0 (.inl rIdx))
          (hrU : ∀ z, H0.rooted.graph.Adj (.inl rIdx) z → z = .inr rNbr)
          (pr1 pr2 : Fin H0.v × Fin H0.v),
          pr1 ∈ cutS → fInt pr1.2 = tNode → pr2 ∈ cutS → fInt pr2.2 = tNode → pr1 = pr2 := by
        intro rIdx tNode rNbr ht hrU pr1 pr2 h1 ht1 h2 ht2
        have h1eq : ∀ pr, pr ∈ cutS → fInt pr.2 = tNode → fInt pr.1 = g0 (.inr rNbr) := by
          intro pr hpr hpt
          have hmem := (Finset.mem_filter.mp hpr).2
          have hu1 := (Finset.mem_filter.mp hmem.1).2
          rcases Finset.mem_image.mp hu1 with ⟨w1, _, hw1⟩
          have hadjG := (hiff (fInt pr.1) (fInt pr.2) (hSint_rg _ hu1)).mp (hfInt_adj pr.1 pr.2 hmem.2.2)
          rw [← hw1, hpt, ht] at hadjG
          rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e hadjG with ⟨z2, hz2, hz2_eq⟩
          rw [g0.injective hz2_eq] at hz2
          rw [← hw1, Sum.inr.inj (hrU (.inr w1) (H0.rooted.graph.symm.symm _ _ hz2))]
        exact Prod.ext (fInt.injective ((h1eq pr1 h1 ht1).trans (h1eq pr2 h2 ht2).symm))
          (fInt.injective (ht1.trans ht2.symm))
      have hsub : cutS ⊆ (cutS.filter (fun pr => fInt pr.2 = p)) ∪ (cutS.filter (fun pr => fInt pr.2 = q)) := by
        intro pr hpr; have hmem := (Finset.mem_filter.mp hpr).2
        have h2_not : fInt pr.2 ∉ Sint := fun hm =>
          (Finset.mem_compl.mp hmem.2.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        rcases hsep_in (fInt pr.1) (fInt pr.2) (Finset.mem_filter.mp hmem.1).2 h2_not
          (hfInt_adj pr.1 pr.2 hmem.2.2) with hp | hq
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, hp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpr, hq⟩)
      have hc1 : (cutS.filter (fun pr => fInt pr.2 = p)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb =>
          huniq 0 p H0.r1_nbr rfl H0.r1_unique_nbr a b (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
            (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
      have hc2 : (cutS.filter (fun pr => fInt pr.2 = q)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb =>
          huniq 1 q H0.r2_nbr rfl H0.r2_unique_nbr a b (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
            (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hsmall : T.card ≤ 3 * a ∨ Tᶜ.card ≤ 3 * a := by
      by_contra h; push Not at h; have := H0.interior_edge_cut T h.1 h.2; omega
    rcases hsmall with hT_sm | hTc_sm
    · have hTc_ge : 3 ≤ Tᶜ.card := by have := Finset.card_compl T; rw [Fintype.card_fin] at this; omega
      let bad := Tᶜ.filter (fun y => fInt y = p ∨ fInt y = q)
      have hbad_le : bad.card ≤ 2 := by
        have hsub : bad ⊆ (bad.filter (fun y => fInt y = p)) ∪ (bad.filter (fun y => fInt y = q)) := by
          intro y hy; rcases (Finset.mem_filter.mp hy).2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h2⟩)
        have c1 : (bad.filter (fun y => fInt y = p)).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb => fInt.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        have c2 : (bad.filter (fun y => fInt y = q)).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb => fInt.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      obtain ⟨y, hyT, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : bad.card < Tᶜ.card)
      have hyp : fInt y ≠ p := fun h => hyn (Finset.mem_filter.mpr ⟨hyT, Or.inl h⟩)
      have hyq : fInt y ≠ q := fun h => hyn (Finset.mem_filter.mpr ⟨hyT, Or.inr h⟩)
      have hx_in : fInt w0 ∈ Sint := Finset.mem_image.mpr ⟨w0', Finset.mem_univ _, hw0.symm⟩
      have hy_not : fInt y ∉ Sint := fun hm => (Finset.mem_compl.mp hyT) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      rcases two_cut_no_short_entry_ex H0.rooted.interiorGraph G' hcard_int H0.interior_two_connected
        fInt hfInt_adj Sint p q hp_not hq_not hsep_in w0 y hx_in hy_not hyp hyq with ⟨path, _, hsup, hlen_le⟩
      have hSR : (↑Sint ∪ {p} : Set (Fin n)) ⊆ Set.range φ := by
        rintro u (hu | rfl); exact hSint_rg u hu; exact hp_rg
      rcases walk_lift_to_planted hiff hSR path
        (fun u hu => by rcases hsup u hu with hS | rfl | rfl; exact Or.inl (Or.inl hS); exact Or.inl (Or.inr rfl); exact Or.inr rfl)
        with ⟨pathG, hlen, hsp⟩
      have hgt := planted_H0_dist_gt H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e pathG
        (fun z hz => by rcases hsup z (hsp ▸ hz) with hS | h1 | h2
                        · rcases Finset.mem_image.mp hS with ⟨w, _, hw⟩; exact Or.inl ⟨w, hw.symm⟩
                        · exact Or.inr (Or.inl h1)
                        · exact Or.inr (Or.inr h2))
      have : (Finset.univ.filter (fun v : Fin H0.v => fInt v ∈ Sint)).card = T.card := rfl
      omega
    · by_cases hTc_empty : Tᶜ = ∅
      · -- Subcase A1: fInt fills int(r0, e), so f (.inl i) ∈ {p, q}; reduces to P.forbH0_disj via iso_H0_planted
        have hT_all : ∀ w : Fin H0.v, fInt w ∈ Sint := fun w => by
          by_contra hnot; have hm : w ∈ Tᶜ := Finset.mem_compl.mpr fun h => hnot (Finset.mem_filter.mp h).2
          rw [hTc_empty] at hm; exact Finset.notMem_empty _ hm
        have hf_G : IsCopyH0 H0 G f := by
          intro z1 z2 hadj
          cases z1 with
          | inr w1 => exact (hiff (f (.inr w1)) (f z2) (hSint_rg _ (hT_all w1))).mp (hf_copy (.inr w1) z2 hadj)
          | inl i => cases z2 with
            | inr w2 => exact G.symm.symm _ _ ((hiff (f (.inr w2)) (f (.inl i)) (hSint_rg _ (hT_all w2))).mp (hf_copy (.inr w2) (.inl i) (H0.rooted.graph.symm.symm _ _ hadj)))
            | inl j => exact (H0.rooted.no_root_edge i j hadj).elim
        exact iso_H0_planted H1 H0 P E_U hEU_in_U {()} φs hds hpd () (by simp) e0 he0 f hf_G hf_roots
      · -- Subcase A3: 1 ≤ |Tᶜ| ≤ 3*a
        have hTc_ne : Tᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTc_empty
        let Sout : Finset (Fin n) := (insert p (insert q Sint))ᶜ
        have hsep_out : ∀ u1 u2 : Fin n, u1 ∈ Sout → u2 ∉ Sout → G'.Adj u1 u2 → u2 = p ∨ u2 = q := by
          intro u1 u2 hu1 hu2 hadj
          by_cases h2p : u2 = p; · exact Or.inl h2p
          by_cases h2q : u2 = q; · exact Or.inr h2q
          have h2S : u2 ∈ Sint := by by_contra hnot; exact hu2 (Finset.mem_compl.mpr (by simp [h2p, h2q, hnot]))
          have h1_notS : u1 ∉ Sint := fun hm => (Finset.mem_compl.mp hu1) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
          rcases hsep_in u2 u1 h2S h1_notS (G'.symm.symm _ _ hadj) with rfl | rfl
          · exact ((Finset.mem_compl.mp hu1) (Finset.mem_insert_self _ _)).elim
          · exact ((Finset.mem_compl.mp hu1) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).elim
        have hno_pq : ¬G'.Adj p q := by
          intro hadj
          have hadjG := (hiff p q hp_rg).mp hadj
          have hgt := planted_H0_no_short_bypass H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e
            (.cons hadjG .nil) (fun z hz r' hr' e' w' heq => by
              have : r' = () := Finset.mem_singleton.mp hr'; subst this
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl
              · rw [h0MapOf_inl0] at heq; cases φ.injective heq
              · change h0MapOf H1 H0 P φ hdisjU e (.inl 1) = _ at heq; rw [h0MapOf_inl1] at heq
                cases he2 : e.val.2 with
                | inl _ => rw [he2] at heq; cases φ.injective heq
                | inr u =>
                  have heq' : u = φ (.inr (.inr (e', w'))) := by simpa [he2] using heq
                  exact hdisjU _ (heq' ▸ P.posH0_in_U e.val e.property u he2))
          simp at hgt
        by_cases hhas_out : ∃ y : Fin H0.v, fInt y ∈ Sout
        · rcases hhas_out with ⟨y, hy_out⟩
          have hw0_not_out : fInt w0 ∉ Sout := fun hm =>
            (Finset.mem_compl.mp hm) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨w0', Finset.mem_univ _, hw0.symm⟩)))
          have hw0_ne_p : fInt w0 ≠ p := fun h => hp_not (h ▸ Finset.mem_image.mpr ⟨w0', Finset.mem_univ _, hw0.symm⟩)
          have hw0_ne_q : fInt w0 ≠ q := fun h => hq_not (h ▸ Finset.mem_image.mpr ⟨w0', Finset.mem_univ _, hw0.symm⟩)
          have hfilt_le : (Finset.univ.filter (fun v : Fin H0.v => fInt v ∈ Sout)).card ≤ Tᶜ.card :=
            Finset.card_le_card fun v hv => Finset.mem_compl.mpr fun hT =>
              (Finset.mem_compl.mp (Finset.mem_filter.mp hv).2)
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mp hT).2))
          rcases two_cut_no_short_entry_ex H0.rooted.interiorGraph G' hcard_int H0.interior_two_connected
            fInt hfInt_adj Sout p q (fun hm => (Finset.mem_compl.mp hm) (Finset.mem_insert_self _ _))
            (fun hm => (Finset.mem_compl.mp hm) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            hsep_out y w0 hy_out hw0_not_out hw0_ne_p hw0_ne_q with ⟨path, hpath, _, hlen_le⟩
          -- path cannot hit any H0-interior of block r0 (length ≤ 3*a+1 ≤ v1+3*a+20)
          have hav : ∀ z ∈ path.support, ∀ (e' : P.posH0) (w' : Fin H0.v), z ≠ φ (.inr (.inr (e', w'))) := by
            intro z hz e' w' heq
            let g' := h0MapOf H1 H0 P φ hdisjU e'
            let S' : Finset (Fin n) := Finset.univ.image (fun w1 : Fin H0.v => g' (.inr w1))
            have hS'_rg : ∀ u ∈ S', u ∈ Set.range φ := fun u hu => by
              rcases Finset.mem_image.mp hu with ⟨w1, _, rfl⟩
              exact ⟨.inr (.inr (e', w1)), (h0MapOf_inr H1 H0 P φ hdisjU e' w1).symm⟩
            have hp'_rg : g' (.inl 0) ∈ Set.range φ := ⟨.inl e'.val.1, (h0MapOf_inl0 H1 H0 P φ hdisjU e').symm⟩
            have hzS' : z ∈ S' := heq ▸ Finset.mem_image.mpr ⟨w', Finset.mem_univ _, rfl⟩
            have hp_not' : p ∉ S' := fun hm => by
              rcases Finset.mem_image.mp hm with ⟨_, _, hw1⟩
              change φ (.inr (.inr (e', _))) = φ (.inl e.val.1) at hw1; cases φ.injective hw1
            have hq_not' : q ∉ S' := fun hm => by
              rcases Finset.mem_image.mp hm with ⟨w1, _, hw1⟩
              change φ (.inr (.inr (e', w1))) = h0MapOf H1 H0 P φ hdisjU e (.inl 1) at hw1
              rw [h0MapOf_inl1] at hw1; cases he2 : e.val.2 with
              | inl _ => rw [he2] at hw1; cases φ.injective hw1
              | inr u =>
                have hw1' : φ (.inr (.inr (e', w1))) = u := by simpa [he2] using hw1
                exact hdisjU _ (hw1' ▸ P.posH0_in_U e.val e.property u he2)
            have hsep' : ∀ u1 u2 : Fin n, u1 ∈ S' → u2 ∉ S' → G'.Adj u1 u2 → u2 = g' (.inl 0) ∨ u2 = g' (.inl 1) := by
              intro u1 u2 hu1 hu2 hadj
              have hadjG := (hiff u1 u2 (hS'_rg u1 hu1)).mp hadj
              rcases Finset.mem_image.mp hu1 with ⟨w1, _, rfl⟩
              rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e' hadjG with ⟨z2, _, hz2⟩
              cases z2 with
              | inl i => fin_cases i; exact Or.inl hz2.symm; exact Or.inr hz2.symm
              | inr w2 => exact (hu2 (Finset.mem_image.mpr ⟨w2, Finset.mem_univ _, hz2⟩)).elim
            have hfirst : ∀ {u1 u2 : Fin n} (pw : G'.Walk u1 u2), u1 ∈ S' → u2 ∉ S' →
                ∃ (ex : Fin n) (seg : G'.Walk u1 ex),
                  (ex = g' (.inl 0) ∨ ex = g' (.inl 1)) ∧
                  (∀ u ∈ seg.support, u ∈ S' ∨ u = ex) ∧ seg.length ≤ pw.length ∧ ex ∈ pw.support := by
              intro u1 u2 pw; induction pw with
              | nil => intro h1 h2; exact (h2 h1).elim
              | @cons a1 a2 _ hadj pw' ih =>
                intro h1 h3; by_cases h2 : a2 ∈ S'
                · rcases ih h2 h3 with ⟨ex, seg, he, hsup, hle, hm⟩
                  exact ⟨ex, .cons hadj seg, he, fun u hu => by
                    rcases List.mem_cons.mp hu with rfl | hu'; exact Or.inl h1; exact hsup u hu',
                    by simp; omega, List.mem_cons_of_mem _ hm⟩
                · exact ⟨a2, .cons hadj .nil, hsep' a1 a2 h1 h2 hadj, fun u hu => by
                    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hu
                    rcases hu with rfl | rfl; exact Or.inl h1; exact Or.inr rfl,
                    by simp, List.mem_cons_of_mem _ pw'.start_mem_support⟩
            let pL := path.takeUntil z hz
            let pR := path.dropUntil z hz
            have hsplit_len : pL.length + pR.length = path.length := by
              have h := congrArg SimpleGraph.Walk.length (path.take_spec hz)
              rw [SimpleGraph.Walk.length_append] at h; exact h
            have hsplit_nd : (pL.support.dropLast).Disjoint pR.support := by
              have hnd : path.support.Nodup := hpath.support_nodup
              have hsp : path.support = pL.support ++ pR.support.tail := by
                have h := congrArg SimpleGraph.Walk.support (path.take_spec hz)
                rw [SimpleGraph.Walk.support_append] at h; exact h.symm
              intro u huL huR; rw [hsp] at hnd; have hnd_app := List.nodup_append.mp hnd
              by_cases huz : u = z
              · subst huz
                have hne : pL.support ≠ [] := SimpleGraph.Walk.support_ne_nil pL
                have hL_end : pL.support = pL.support.dropLast ++ [u] := by
                  simpa [SimpleGraph.Walk.getLast_support pL] using (List.dropLast_append_getLast hne).symm
                rw [hL_end] at hnd_app
                exact (List.nodup_append.mp hnd_app.1).2.2 u huL u (List.mem_singleton_self u) rfl
              · have huR_tail : u ∈ pR.support.tail := by
                  have hne : pR.support ≠ [] := SimpleGraph.Walk.support_ne_nil pR
                  cases hs : pR.support with
                  | nil => exact (hne hs).elim
                  | cons hd tl =>
                    have : hd = z := by have h1 := SimpleGraph.Walk.support_eq_cons pR; rw [hs] at h1; exact (List.cons.inj h1).1
                    subst this; rw [hs] at huR; exact (List.mem_cons.mp huR).resolve_left huz
                exact hnd_app.2.2 u (List.dropLast_subset _ huL) u huR_tail rfl
            rcases hfirst pL.reverse hzS' hp_not' with ⟨e1, seg1, he1, hsup1, hle1, hm1⟩
            rcases hfirst pR hzS' hq_not' with ⟨e2, seg2, he2, hsup2, hle2, hm2⟩
            have hne_e : e1 ≠ e2 := fun heq_e => by
              have hm1' : e1 ∈ pL.support := by simpa [SimpleGraph.Walk.support_reverse] using hm1
              have hnot_z : e1 ≠ z := fun h => by
                have : z ∉ S' := by
                  rw [← h]; rcases he1 with h1 | h1 <;> rw [h1] <;>
                    intro hm <;> rcases Finset.mem_image.mp hm with ⟨_, _, hw1⟩ <;> cases g'.injective hw1
                exact this hzS'
              have hne : pL.support ≠ [] := SimpleGraph.Walk.support_ne_nil pL
              have hm1_dl : e1 ∈ pL.support.dropLast := by
                have h := (List.dropLast_append_getLast hne).symm
                rw [SimpleGraph.Walk.getLast_support pL] at h; rw [h] at hm1'
                exact (List.mem_append.mp hm1').resolve_right (by simpa using hnot_z)
              exact hsplit_nd hm1_dl (heq_e ▸ hm2)
            have hex_raw : ∃ raw : G'.Walk (g' (.inl 0)) (g' (.inl 1)),
                raw.length ≤ path.length ∧
                ∀ u ∈ raw.support, (∃ w1 : Fin H0.v, u = g' (.inr w1)) ∨ u = g' (.inl 0) ∨ u = g' (.inl 1) := by
              have hsum : seg1.length + seg2.length ≤ path.length := by have := pL.length_reverse; omega
              rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
              · exact absurd (h1.trans h2.symm) hne_e
              · refine ⟨(seg1.reverse.append seg2).copy h1 h2,
                  by simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; exact hsum,
                  fun u hu => by
                    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_reverse] at hu
                    rcases List.mem_append.mp hu with hL | hR
                    · rw [List.mem_reverse] at hL; rcases hsup1 u hL with hS | hE
                      · rcases Finset.mem_image.mp hS with ⟨w1, _, hw1⟩; exact Or.inl ⟨w1, hw1.symm⟩
                      · exact Or.inr (Or.inl (hE.trans h1))
                    · rcases hsup2 u (List.mem_of_mem_tail hR) with hS | hE
                      · rcases Finset.mem_image.mp hS with ⟨w1, _, hw1⟩; exact Or.inl ⟨w1, hw1.symm⟩
                      · exact Or.inr (Or.inr (hE.trans h2))⟩
              · refine ⟨(seg2.reverse.append seg1).copy h2 h1,
                  by simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega,
                  fun u hu => by
                    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_reverse] at hu
                    rcases List.mem_append.mp hu with hL | hR
                    · rw [List.mem_reverse] at hL; rcases hsup2 u hL with hS | hE
                      · rcases Finset.mem_image.mp hS with ⟨w1, _, hw1⟩; exact Or.inl ⟨w1, hw1.symm⟩
                      · exact Or.inr (Or.inl (hE.trans h2))
                    · rcases hsup1 u (List.mem_of_mem_tail hR) with hS | hE
                      · rcases Finset.mem_image.mp hS with ⟨w1, _, hw1⟩; exact Or.inl ⟨w1, hw1.symm⟩
                      · exact Or.inr (Or.inr (hE.trans h1))⟩
              · exact absurd (h1.trans h2.symm) hne_e
            rcases hex_raw with ⟨raw, hraw_len, hraw_sup⟩
            have hSR' : (↑S' ∪ {g' (.inl 0)} : Set (Fin n)) ⊆ Set.range φ := by
              rintro u (hu | rfl); exact hS'_rg u hu; exact hp'_rg
            rcases walk_lift_to_planted hiff hSR' raw
              (fun u hu => by rcases hraw_sup u hu with ⟨w1, rfl⟩ | rfl | rfl
                              · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨w1, Finset.mem_univ _, rfl⟩))
                              · exact Or.inl (Or.inr rfl)
                              · exact Or.inr rfl) with ⟨rawG, hlenR, hspR⟩
            have hgt := planted_H0_dist_gt H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e' rawG
              (fun u hu => hraw_sup u (hspR ▸ hu))
            omega
          -- path avoids all H0-interiors of block r0, so starting from p ∈ range φ it stays in range φ
          have hlift : ∀ {u1 u2 : Fin n} (pw : G'.Walk u1 u2), u1 ∈ Set.range φ →
              (∀ z ∈ pw.support, ∀ (e' : P.posH0) (w' : Fin H0.v), z ≠ φ (.inr (.inr (e', w')))) →
              ∃ pwG : G.Walk u1 u2, pwG.length = pw.length ∧ pwG.support = pw.support := by
            intro u1 u2 pw; induction pw with
            | nil => intro _ _; exact ⟨.nil, rfl, rfl⟩
            | @cons a1 a2 _ hadj pw' ih =>
              intro h1 hav'
              have hadjG := (hiff a1 a2 h1).mp hadj
              have h2 := planted_singleton_step_in_range H1 H0 P E_U hEU_in_U φs hds hadjG h1
                (hav' a1 List.mem_cons_self) (hav' a2 (List.mem_cons_of_mem _ pw'.start_mem_support))
              rcases ih h2 (fun z hz => hav' z (List.mem_cons_of_mem _ hz)) with ⟨pwG, hlenG, hspG⟩
              exact ⟨.cons hadjG pwG, by simp [hlenG], by simp [hspG]⟩
          rcases hlift path hp_rg hav with ⟨pathG, hlenG, hspG⟩
          have hgt := planted_H0_no_short_bypass H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e pathG
            (fun z hz r' hr' e' w' => by have : r' = () := Finset.mem_singleton.mp hr'; subst this; exact hav z (hspG ▸ hz) e' w')
          omega
        · -- Every y ∈ Tᶜ maps into {p, q}; cycle-neighbor contradiction (all edges touch Sint or p)
          push Not at hhas_out
          have hTc_pq : ∀ y ∈ Tᶜ, fInt y = p ∨ fInt y = q := fun y hy => by
            have hnotS : fInt y ∉ Sint := fun hm => (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            have hmem : fInt y ∈ insert p (insert q Sint) := by by_contra hnot; exact hhas_out y (Finset.mem_compl.mpr hnot)
            simp only [Finset.mem_insert] at hmem
            rcases hmem with h | h | h; exact Or.inl h; exact Or.inr h; exact (hnotS h).elim
          rcases hTc_ne with ⟨y0, hy0⟩
          let u1 : Fin H0.v := ⟨(y0.val + 1) % H0.v, Nat.mod_lt _ H0.hv_pos⟩
          let u2 : Fin H0.v := ⟨(y0.val + H0.v - 1) % H0.v, Nat.mod_lt _ H0.hv_pos⟩
          have hlt := y0.isLt
          have hne12 : u1 ≠ u2 := fun h => by
            have hv := congrArg Fin.val h
            change (y0.val + 1) % H0.v = (y0.val + H0.v - 1) % H0.v at hv
            by_cases h1 : y0.val + 1 < H0.v
            · rw [Nat.mod_eq_of_lt h1] at hv
              by_cases h2 : y0.val = 0
              · rw [h2, show 0 + H0.v - 1 = H0.v - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
            · rw [show y0.val + 1 = H0.v by omega, Nat.mod_self,
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          have ha1 : H0.rooted.interiorGraph.Adj y0 u1 := H0.interior_contains_cycle y0 u1 (Or.inl rfl)
          have ha2 : H0.rooted.interiorGraph.Adj y0 u2 := H0.interior_contains_cycle y0 u2 (Or.inr (by
            change y0.val = ((y0.val + H0.v - 1) % H0.v + 1) % H0.v
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show y0.val + H0.v - 1 + 1 = y0.val + H0.v by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hlt]))
          have hcontra : ∀ (rIdx : Fin 2) (tNode : Fin n) (rNbr : Fin H0.v),
              tNode = g0 (.inl rIdx) →
              (∀ z, H0.rooted.graph.Adj (.inl rIdx) z → z = .inr rNbr) →
              ∀ u, H0.rooted.interiorGraph.Adj y0 u → fInt y0 = tNode → u ∈ T → fInt u = g0 (.inr rNbr) := by
            intro rIdx tNode rNbr ht hrU u ha hp0 huT
            have huS := (Finset.mem_filter.mp huT).2
            rcases Finset.mem_image.mp huS with ⟨wu, _, hwu⟩
            have hadjG := (hiff (fInt u) (fInt y0) (hSint_rg _ huS)).mp (hfInt_adj u y0 (H0.rooted.interiorGraph.symm.symm _ _ ha))
            rw [← hwu, hp0, ht] at hadjG
            rcases planted_H0_int_edge_mem H1 H0 P E_U hEU_in_U {()} φs hds hpd (Finset.mem_singleton_self ()) e hadjG with ⟨z2, hz2, hz2_eq⟩
            rw [g0.injective hz2_eq] at hz2
            rw [← hwu, Sum.inr.inj (hrU (.inr wu) (H0.rooted.graph.symm.symm _ _ hz2))]
          rcases hTc_pq y0 hy0 with hp0 | hq0
          · by_cases h1T : u1 ∈ T
            · by_cases h2T : u2 ∈ T
              · exact hne12 (fInt.injective ((hcontra 0 p H0.r1_nbr rfl H0.r1_unique_nbr u1 ha1 hp0 h1T).trans
                  (hcontra 0 p H0.r1_nbr rfl H0.r1_unique_nbr u2 ha2 hp0 h2T).symm))
              · rcases hTc_pq u2 (Finset.mem_compl.mpr h2T) with h2p | h2q
                · exact G'.loopless.irrefl (fInt y0) (by have h := hfInt_adj y0 u2 ha2; rwa [h2p, ← hp0] at h)
                · exact hno_pq (by have h := hfInt_adj y0 u2 ha2; rwa [hp0, h2q] at h)
            · rcases hTc_pq u1 (Finset.mem_compl.mpr h1T) with h1p | h1q
              · exact G'.loopless.irrefl (fInt y0) (by have h := hfInt_adj y0 u1 ha1; rwa [h1p, ← hp0] at h)
              · exact hno_pq (by have h := hfInt_adj y0 u1 ha1; rwa [hp0, h1q] at h)
          · by_cases h1T : u1 ∈ T
            · by_cases h2T : u2 ∈ T
              · exact hne12 (fInt.injective ((hcontra 1 q H0.r2_nbr rfl H0.r2_unique_nbr u1 ha1 hq0 h1T).trans
                  (hcontra 1 q H0.r2_nbr rfl H0.r2_unique_nbr u2 ha2 hq0 h2T).symm))
              · rcases hTc_pq u2 (Finset.mem_compl.mpr h2T) with h2p | h2q
                · exact hno_pq (G'.symm.symm _ _ (by have h := hfInt_adj y0 u2 ha2; rwa [hq0, h2p] at h))
                · exact G'.loopless.irrefl (fInt y0) (by have h := hfInt_adj y0 u2 ha2; rwa [h2q, ← hq0] at h)
            · rcases hTc_pq u1 (Finset.mem_compl.mpr h1T) with h1p | h1q
              · exact hno_pq (G'.symm.symm _ _ (by have h := hfInt_adj y0 u1 ha1; rwa [hq0, h1p] at h))
              · exact G'.loopless.irrefl (fInt y0) (by have h := hfInt_adj y0 u1 ha1; rwa [h1q, ← hq0] at h)
  · -- Case B: fInt avoids all H0-interiors of block r0; stays in range φ, reduces to iso_H0_planted!
    push Not at hhit
    have hnbr_rg : ∃ w_start : Fin H0.v, fInt w_start ∈ Set.range φ := by
      rcases hf_roots with ⟨h0, _⟩ | ⟨h1, _⟩
      · have hadjG := (hiff (φ (.inl e0.1)) (fInt H0.r1_nbr) ⟨.inl e0.1, rfl⟩).mp (h0 ▸ hf_copy (.inl 0) (.inr H0.r1_nbr) H0.r1_adj)
        refine ⟨H0.r1_nbr, planted_singleton_step_in_range H1 H0 P E_U hEU_in_U φs hds hadjG ⟨.inl e0.1, rfl⟩
          (fun e w h => by cases φ.injective h) (fun e w => hhit e H0.r1_nbr w)⟩
      · have hadjG := (hiff (φ (.inl e0.1)) (fInt H0.r2_nbr) ⟨.inl e0.1, rfl⟩).mp (h1 ▸ hf_copy (.inl 1) (.inr H0.r2_nbr) H0.r2_adj)
        refine ⟨H0.r2_nbr, planted_singleton_step_in_range H1 H0 P E_U hEU_in_U φs hds hadjG ⟨.inl e0.1, rfl⟩
          (fun e w h => by cases φ.injective h) (fun e w => hhit e H0.r2_nbr w)⟩
    rcases hnbr_rg with ⟨w_start, hw_rg⟩
    have hstep_int : ∀ {w1 w2 : Fin H0.v} (pw : H0.rooted.interiorGraph.Walk w1 w2),
        fInt w1 ∈ Set.range φ → fInt w2 ∈ Set.range φ := by
      intro w1 w2 pw; induction pw with
      | nil => exact id
      | @cons a1 a2 _ hadj _ ih =>
        intro h1; apply ih
        exact planted_singleton_step_in_range H1 H0 P E_U hEU_in_U φs hds
          ((hiff (fInt a1) (fInt a2) h1).mp (hfInt_adj a1 a2 hadj)) h1 (fun e w => hhit e a1 w) (fun e w => hhit e a2 w)
    have hall_rg : ∀ w : Fin H0.v, fInt w ∈ Set.range φ := fun w =>
      let ⟨pw⟩ := H0.interior_conn.preconnected w_start w; hstep_int pw hw_rg
    have hf_G : IsCopyH0 H0 G f := by
      intro z1 z2 hadj
      cases z1 with
      | inr w1 => exact (hiff (f (.inr w1)) (f z2) (hall_rg w1)).mp (hf_copy (.inr w1) z2 hadj)
      | inl i => cases z2 with
        | inr w2 => exact G.symm.symm _ _ ((hiff (f (.inr w2)) (f (.inl i)) (hall_rg w2)).mp (hf_copy (.inr w2) (.inl i) (H0.rooted.graph.symm.symm _ _ hadj)))
        | inl j => exact (H0.rooted.no_root_edge i j hadj).elim
    exact iso_H0_planted H1 H0 P E_U hEU_in_U {()} φs hds hpd () (by simp) e0 he0 f hf_G hf_roots

/-- Corollary: any forbidden H1-copy or H0-copy rooted at φ in E_U ∪ omegaEdges(φ) ∪ S'
must contain at least one edge of S' \ (E_U ∪ omegaEdges(φ)) incident to Set.range φ. -/

private theorem solve_H1 : OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H1 := by
  classical
  intro a b ha hab
  obtain ⟨H1⟩ := exists_graphH1 (by omega : 1 ≤ a) hab
  obtain ⟨H0⟩ := exists_graphH0 (v1 := H1.v) (by omega : 1 ≤ a) hab
  refine ⟨H1.v, H1.rooted.graph, H1.special, H0.v, H0.rooted.graph, H0.r1_nbr, H0.r2_nbr, ?_, ?_,
    H1.root_adj_special, H0.r1_adj, H0.r2_adj, ?_⟩
  · refine ⟨H1.hv_pos, H1.rooted.no_root_edge, ?_, ?_⟩
    · have heq : ∀ inst : Fintype H1.rooted.graph.edgeSet,
          H1.rooted.edgeCount = (@SimpleGraph.edgeFinset _ H1.rooted.graph inst).card :=
        fun inst => congrArg Finset.card (Finset.ext fun e => by simp [SimpleGraph.mem_edgeFinset])
      rw [← heq _]; exact H1.balanced_eq
    · intro T hT hTu
      have h := H1.strict_balance T hT hTu
      have hsub_eq : ∀ (inst : Fintype H1.rooted.graph.edgeSet)
          (dp : DecidablePred fun e : Sym2 (Fin 1 ⊕ Fin H1.v) => ∀ x ∈ e, x.elim (fun _ => True) (· ∈ T)),
          H1.rooted.subEdgeCount T = (@Finset.filter _ _ dp (@SimpleGraph.edgeFinset _ H1.rooted.graph inst)).card := fun inst dp => by
        dsimp only [RootedGraph.subEdgeCount]
        refine congrArg Finset.card (Finset.ext fun e => ?_)
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨he, hall⟩; refine ⟨he, fun x hx => ?_⟩; cases x with | inl _ => trivial | inr u => exact hall (.inr u) hx
        · rintro ⟨he, hall⟩; refine ⟨he, fun x hx => ?_⟩; cases x with | inl _ => trivial | inr u => exact hall (.inr u) hx
      rw [← hsub_eq _ _]; exact h
  · refine ⟨H0.hv_pos, H0.rooted.no_root_edge, ?_, ?_⟩
    · have heq : ∀ inst : Fintype H0.rooted.graph.edgeSet,
          H0.rooted.edgeCount = (@SimpleGraph.edgeFinset _ H0.rooted.graph inst).card :=
        fun inst => congrArg Finset.card (Finset.ext fun e => by simp [SimpleGraph.mem_edgeFinset])
      rw [← heq _]; exact H0.balanced_eq
    · intro T hT hTu
      have h := H0.strict_balance T hT hTu
      have hsub_eq : ∀ (inst : Fintype H0.rooted.graph.edgeSet)
          (dp : DecidablePred fun e : Sym2 (Fin 2 ⊕ Fin H0.v) => ∀ x ∈ e, x.elim (fun _ => True) (· ∈ T)),
          H0.rooted.subEdgeCount T = (@Finset.filter _ _ dp (@SimpleGraph.edgeFinset _ H0.rooted.graph inst)).card := fun inst dp => by
        dsimp only [RootedGraph.subEdgeCount]
        refine congrArg Finset.card (Finset.ext fun e => ?_)
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨he, hall⟩; refine ⟨he, fun x hx => ?_⟩; cases x with | inl _ => trivial | inr u => exact hall (.inr u) hx
        · rintro ⟨he, hall⟩; refine ⟨he, fun x hx => ?_⟩; cases x with | inl _ => trivial | inr u => exact hall (.inr u) hx
      rw [← hsub_eq _ _]; exact h
  · intro n r c p U pos EU C φ hr hp hpos hEU hφ hC
    have hC_disj : ∀ e ∈ C, ∀ w ∈ e, ∀ z, w ≠ φ z := fun e he w hw z h => hC e he w hw ⟨z, h.symm⟩
    have hM_eq_aux : ∀ (P : TreePattern a n) (hPe : P.numRoot = r ∧ P.numChild = c), True := fun _ _ => trivial
    -- Build TreePattern for H1 isolation (forbH0 := ∅)
    let P1 : TreePattern a n := {
      numRoot := r
      hroot_pos := hr
      numChild := c
      parent := p
      parent_lt := hp
      U := U
      posH0 := pos
      posH0_in_U := fun e he => (hpos e he).2.1
      posH0_ne := fun e he => (hpos e he).1
      forbH1 := Finset.univ
      forbH0 := ∅
      forbH0_in_U := fun _ h => (Finset.notMem_empty _ h).elim
      forbH0_ne := fun _ h => (Finset.notMem_empty _ h).elim
      forbH0_disj := fun _ h => (Finset.notMem_empty _ h).elim
      girth_gt := fun e he q hq w => (hpos e he).2.2 q hq w
    }
    have hM_eq_any : ∀ (i1 : Fintype H1.rooted.graph.edgeSet) (i0 : Fintype H0.rooted.graph.edgeSet),
        (EU ∪
          (Finset.univ.biUnion fun i => (@SimpleGraph.edgeFinset _ H1.rooted.graph i1).image (Sym2.map fun z => z.elim (fun _ => φ (.inl (p i))) fun u => if h : u = H1.special then φ (.inl (Fin.natAdd r i)) else φ (.inr (.inl (i, ⟨u, h⟩))))) ∪
          (Finset.univ.biUnion fun e : pos => (@SimpleGraph.edgeFinset _ H0.rooted.graph i0).image (Sym2.map fun z => z.elim (fun j => if j = 0 then φ (.inl e.1.1) else e.1.2.elim (φ ∘ .inl) id) fun u => φ (.inr (.inr (e, u)))))) =
        plantedEdges H1 H0 P1 EU {()} (fun _ => φ) (fun _ _ z => hφ z) := fun i1 i0 => by
      dsimp only [plantedEdges, omegaEdges]
      rw [Finset.singleton_biUnion, Finset.union_assoc]
      congr 1; congr 1
      · refine Finset.biUnion_congr rfl fun i _ => ?_
        dsimp only [rootedCopyEdges]
        have hfn : (fun z => z.elim (fun _ => φ (.inl (p i))) fun u => if h : u = H1.special then φ (.inl (Fin.natAdd r i)) else φ (.inr (.inl (i, ⟨u, h⟩)))) =
            (h1MapOf H1 H0 P1 φ i : Fin 1 ⊕ Fin H1.v → Fin n) := by
          funext z; cases z with
          | inl j => rfl
          | inr u => by_cases h : u = H1.special <;> simp [h1MapOf, TreePattern.childIdx, Fin.natAdd, h, P1]
        rw [hfn]
        ext ed; simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
      · refine Finset.biUnion_congr rfl fun e _ => ?_
        dsimp only [rootedCopyEdges]
        have hfn : (fun z => z.elim (fun j => if j = 0 then φ (.inl e.1.1) else e.1.2.elim (φ ∘ .inl) id) fun u => φ (.inr (.inr (e, u)))) =
            (h0MapOf H1 H0 P1 φ hφ e : Fin 2 ⊕ Fin H0.v → Fin n) := by
          funext z; cases z with
          | inl j => fin_cases j <;> (cases he2 : e.1.2 <;> simp [h0MapOf, he2])
          | inr u => rfl
        rw [hfn]
        ext ed; simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · intro x f hf hfr
      have hf' : IsCopyH1 H1 (mkGraph (plantedEdges H1 H0 P1 EU {()} (fun _ => φ) (fun _ _ z => hφ z) ∪ C)) f := by
        intro u w hadj
        have h1 := hf u w hadj
        rw [hM_eq_any _ _] at h1
        exact h1
      exact iso_H1_planted_with_extra H1 H0 P1 EU hEU φ hφ C hC_disj x f hf' hfr
    · intro x t f ht_ne ht_U hnot_pos hnot_swap hf hsym
      let P0 : TreePattern a n := {
        numRoot := r
        hroot_pos := hr
        numChild := c
        parent := p
        parent_lt := hp
        U := U
        posH0 := pos
        posH0_in_U := fun e he => (hpos e he).2.1
        posH0_ne := fun e he => (hpos e he).1
        forbH1 := ∅
        forbH0 := {(x, t)}
        forbH0_in_U := fun e he u hu => by rw [Finset.mem_singleton.mp he] at hu; exact ht_U u hu
        forbH0_ne := fun e he => by rw [Finset.mem_singleton.mp he]; exact ht_ne
        forbH0_disj := fun e he => by
          rw [Finset.mem_singleton.mp he]
          refine ⟨hnot_pos, ?_⟩
          cases ht : t with
          | inl q => exact hnot_swap q ht
          | inr _ => trivial
        girth_gt := fun e he q hq w => (hpos e he).2.2 q hq w
      }
      have hP10 : plantedEdges H1 H0 P1 EU {()} (fun _ => φ) (fun _ _ z => hφ z) =
          plantedEdges H1 H0 P0 EU {()} (fun _ => φ) (fun _ _ z => hφ z) := by
        simp only [plantedEdges, Finset.singleton_biUnion, Finset.mem_singleton, dite_true, omegaEdges]
        congr 1; congr 1
        refine Finset.biUnion_congr rfl fun e _ => ?_
        dsimp only [rootedCopyEdges]
        have hfn : (h0MapOf H1 H0 P1 φ hφ e : Fin 2 ⊕ Fin H0.v → Fin n) =
            (h0MapOf H1 H0 P0 φ hφ e : Fin 2 ⊕ Fin H0.v → Fin n) := by
          funext z; cases z with
          | inl j => fin_cases j <;> (cases he2 : e.1.2 <;> simp [h0MapOf, he2])
          | inr u => rfl
        rw [hfn]
      have hf' : IsCopyH0 H0 (mkGraph (plantedEdges H1 H0 P0 EU {()} (fun _ => φ) (fun _ _ z => hφ z) ∪ C)) f := by
        intro u w hadj
        have h1 := hf u w hadj
        rw [hM_eq_any _ _, hP10] at h1
        exact h1
      rcases (Sym2.eq_iff).mp hsym with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact iso_H0_planted_with_extra H1 H0 P0 EU hEU φ hφ C hC_disj (x, t) (Finset.mem_singleton_self _) f hf'
          (Or.inl ⟨h0, by cases t <;> exact h1⟩)
      · exact iso_H0_planted_with_extra H1 H0 P0 EU hEU φ hφ C hC_disj (x, t) (Finset.mem_singleton_self _) f hf'
          (Or.inr ⟨h1, by cases t <;> exact h0⟩)

end ShelahSpencerStepH1

theorem OMA.solution : OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H1 :=
  ShelahSpencerStepH1.solve_H1
