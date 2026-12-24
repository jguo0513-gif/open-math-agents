import FormalConjectures.Paper.ShelahSpencerZeroOneLaw

/-!
# Reduction of ShelahSpencerZeroOneLaw.zeroOne_rational

Splits the proof of Shelah and Spencer (1988) for failure of the first-order convergence law
at rational exponents into four modular components:
- H1: existence of strictly balanced rooted graphs H1 and H0 with the tree-pattern isolation property;
- H2: upper tail bound on max_y |B1(y)| (Event E1);
- H3: probabilistic and combinatorial inequalities (Harris, van den Berg-Kesten, Erdos-Rado sunflower);
- H4: asymptotic parameter and exponential tail bounds for the tree-pattern realization scheme.
The reduction proves tree-pattern sub-balance, universal pattern realization, events E2 and E3,
the first-order tower-parity sentence phi, and non-convergence along n_h = 2^(tower(h)^12).
-/

open FirstOrder Filter MeasureTheory Topology ShelahSpencerZeroOneLaw

namespace OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1

section
open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
∀ a b : ℕ, 0 < a → a < b →
let bal {r v} (G : SimpleGraph (Fin r ⊕ Fin v)) :=
  0 < v ∧ (∀ i j, ¬G.Adj (.inl i) (.inl j)) ∧ b * v = a * G.edgeFinset.card ∧
  ∀ T : Finset (Fin v), T.Nonempty → T ≠ univ →
    (T.card : ℝ) - (a : ℝ) / b * (G.edgeFinset.filter fun e => ∀ x ∈ e, x.elim (fun _ => True) (· ∈ T)).card ≥ 1 / b
∃ (v1 : ℕ) (G1 : SimpleGraph (Fin 1 ⊕ Fin v1)) (sp : Fin v1)
  (v0 : ℕ) (G0 : SimpleGraph (Fin 2 ⊕ Fin v0)) (r1 r2 : Fin v0),
  bal G1 ∧ bal G0 ∧ G1.Adj (.inl 0) (.inr sp) ∧ G0.Adj (.inl 0) (.inr r1) ∧ G0.Adj (.inl 1) (.inr r2) ∧
  ∀ (n r c : ℕ) (p : Fin c → Fin (r + c)) (U : Finset (Fin n))
    (P : Finset (Fin (r + c) × (Fin (r + c) ⊕ Fin n))) (E C : Finset (Sym2 (Fin n)))
    (φ : (Fin (r + c) ⊕ (Fin c × {u // u ≠ sp}) ⊕ (P × Fin v0)) ↪ Fin n),
    1 ≤ r → (∀ i, (p i).val < r + i.val) →
    (∀ e ∈ P, e.2 ≠ .inl e.1 ∧ (∀ u, e.2 = .inr u → u ∈ U) ∧
      ∀ q, e.2 = .inl q → ∀ w : (fromRel fun x y => ∃ i, x = p i ∧ y = Fin.natAdd r i).Walk e.1 q, 3 * a + 10 < w.length) →
    (∀ e ∈ E, ∀ w ∈ e, w ∈ U) → (∀ z, φ z ∉ U) → (∀ e ∈ C, ∀ w ∈ e, w ∉ Set.range φ) →
    let M := E ∪
      (univ.biUnion fun i => G1.edgeFinset.image (Sym2.map fun z => z.elim (fun _ => φ (.inl (p i))) fun u => if h : u = sp then φ (.inl (Fin.natAdd r i)) else φ (.inr (.inl (i, ⟨u, h⟩))))) ∪
      (univ.biUnion fun e : P => G0.edgeFinset.image (Sym2.map fun z => z.elim (fun j => if j = 0 then φ (.inl e.1.1) else e.1.2.elim (φ ∘ .inl) id) fun u => φ (.inr (.inr (e, u)))))
    let G := fromEdgeSet ((M ∪ C : Finset _) : Set _)
    (∀ x (f : Fin 1 ⊕ Fin v1 ↪ Fin n), (∀ u w, G1.Adj u w → G.Adj (f u) (f w)) → f (.inl 0) = φ (.inl x) →
      ∃ i, p i = x ∧ f (.inr sp) = φ (.inl (Fin.natAdd r i))) ∧
    ∀ x t (f : Fin 2 ⊕ Fin v0 ↪ Fin n), t ≠ .inl x → (∀ u, t = .inr u → u ∈ U) → (x, t) ∉ P →
      (∀ q, t = .inl q → (q, .inl x) ∉ P) → (∀ u w, G0.Adj u w → G.Adj (f u) (f w)) →
      s(f (.inl 0), f (.inl 1)) ≠ s(φ (.inl x), t.elim (φ ∘ .inl) id)

def H2 : Prop :=
∀ (a b : ℕ) (ha : 0 < a) (hab : a < b) (v1 : ℕ) (G1 : SimpleGraph (Fin 1 ⊕ Fin v1)) (sp : Fin v1),
  0 < v1 → (∀ i j, ¬G1.Adj (.inl i) (.inl j)) → b * v1 = a * G1.edgeFinset.card →
  (∀ T : Finset (Fin v1), T.Nonempty → T ≠ univ →
    (T.card : ℝ) - (a : ℝ) / b * (G1.edgeFinset.filter fun e => ∀ x ∈ e, x.elim (fun _ => True) (· ∈ T)).card ≥ 1 / b) →
  ∃ C1 N1 : ℕ, 1 ≤ C1 ∧ ∀ n ≥ N1,
    sparseRandomGraph n ((a : ℝ) / b) (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (ha.trans hab)))
      {G | ∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (univ.filter fun v => ∃ f : Fin 1 ⊕ Fin v1 ↪ Fin n, (∀ u w, G1.Adj u w → G.Adj (f u) (f w)) ∧ f (.inl 0) = y ∧ f (.inr sp) = v).card}
      ≤ ENNReal.ofReal (1 / 12)

def H3 : Prop :=
(∀ {α : Type} [DecidableEq α] (E : Finset α) (p : ℝ), 0 ≤ p → p ≤ 1 →
  ∀ (U D : Finset α → Prop), (∀ S T, S ⊆ T → U S → U T) → (∀ S T, S ⊆ T → D T → D S) →
    (∑ S ∈ E.powerset, if U S ∧ D S then p ^ S.card * (1 - p) ^ (E.card - S.card) else 0) ≤
    (∑ S ∈ E.powerset, if U S then p ^ S.card * (1 - p) ^ (E.card - S.card) else 0) *
    (∑ S ∈ E.powerset, if D S then p ^ S.card * (1 - p) ^ (E.card - S.card) else 0)) ∧
(∀ {α β : Type} [DecidableEq α] [DecidableEq β] (E : Finset α) (p : ℝ), 0 ≤ p → p ≤ 1 →
  ∀ (I : Finset β) (A : β → Finset α → Prop), (∀ i ∈ I, ∀ S T, S ⊆ T → A i S → A i T) →
    (∑ S ∈ E.powerset, if ∃ f : β → Finset α, (I : Set β).PairwiseDisjoint f ∧ (∀ i ∈ I, f i ⊆ S) ∧ ∀ i ∈ I, A i (f i) then p ^ S.card * (1 - p) ^ (E.card - S.card) else 0) ≤
    ∏ i ∈ I, ∑ S ∈ E.powerset, if A i S then p ^ S.card * (1 - p) ^ (E.card - S.card) else 0) ∧
(∀ {α : Type} [DecidableEq α] (r k : ℕ), 2 ≤ k → ∀ F : Finset (Finset α),
  (∀ A ∈ F, A.card ≤ r) → Nat.factorial r * (k - 1) ^ r < F.card →
  ∃ (C : Finset α) (S : Finset (Finset α)), S ⊆ F ∧ S.card = k ∧ (∀ A ∈ S, C ⊆ A) ∧
    ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint (A \ C) (B \ C))

def H4 : Prop :=
∀ a b E0 vmax : ℕ, 1 ≤ a → a < b → 1 ≤ E0 → 1 ≤ vmax →
  ∃ N0 : ℕ, ∀ n ≥ N0, ∃ m k_sf : ℕ,
    let t_sf := 2 * E0 * (Nat.factorial E0 * (k_sf - 1) ^ E0 + 1)
    let t_bad := t_sf + k_sf * (2 * vmax * t_sf)
    let q5 := (1 / 8 : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4))
    1 ≤ m ∧ 2 * E0 + 2 ≤ k_sf ∧ 2 * t_bad ≤ m ∧ (n : ℝ) ^ (-(a : ℝ) / (b : ℝ)) ≤ 1 / 2 ∧
    (1 / 4 : ℝ) ^ m ≤ q5 ∧
    ∀ vP Uc mu : ℕ, (vP : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) → (Uc : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) → (mu : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) →
      2 * Uc ≤ n ∧ 2 * vP * (2 * m) + Uc ≤ n ∧
      (16 * ((2 * m : ℕ) : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) ≤ 1 / 16 ∧
      (E0 : ℝ) * (n : ℝ) ^ (2 * E0) * ((m : ℝ) * (mu : ℝ) * (2 * ((Uc + m * vP + 2 * E0 : ℕ) : ℝ)) ^ vmax * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ (k_sf - 2 * E0) ≤ q5 ∧
      ((m : ℝ) * (mu : ℝ) * (2 * ((Uc + m * vP : ℕ) : ℝ)) ^ vmax * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf ≤ q5 ∧
      (n : ℝ) * ((m : ℝ) * (mu : ℝ) * (vmax : ℝ) / (n : ℝ)) ^ k_sf ≤ q5 ∧
      ((m : ℝ) ^ 2 * (mu : ℝ) ^ 2 * (2 * (vmax : ℝ)) ^ vmax * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf ≤ q5 ∧
      (m : ℝ) ^ t_bad * (1 - Real.exp (-2 * (mu : ℝ))) ^ (m - t_bad) ≤ q5

end

/-- Extract coprime-style positive integers a < b with (a : Real) / b = alpha. -/
private lemma exists_nat_ratio_of_not_irrational {alpha : ℝ}
    (halpha : 0 < alpha ∧ alpha < 1) (hrat : ¬Irrational alpha) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ (a : ℝ) / (b : ℝ) = alpha := by
  rw [Irrational, not_not] at hrat
  rcases hrat with ⟨q, hq⟩
  have hqpos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact halpha.1
    exact_mod_cast this
  have hqlt : q < 1 := by
    have : (q : ℝ) < (1 : ℝ) := by rw [hq]; exact halpha.2
    exact_mod_cast this
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hqpos
  have hden_pos : 0 < q.den := q.den_pos
  have hnum_lt_den : q.num < (q.den : ℤ) := by
    have h : (q.num : ℚ) / (q.den : ℚ) < 1 := by rwa [Rat.num_div_den]
    have hden_q : (0 : ℚ) < q.den := by exact_mod_cast hden_pos
    have : (q.num : ℚ) < (q.den : ℚ) := (div_lt_one hden_q).mp h
    exact_mod_cast this
  refine ⟨q.num.toNat, q.den, ?_, ?_, ?_⟩
  · omega
  · omega
  · have hnum_eq : (q.num.toNat : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    rw [hnum_eq, ← hq, Rat.cast_def]

/-- A finite simple graph with r root vertices (Fin r) and v interior vertices (Fin v),
having no edges between roots. -/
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

private structure GraphH1 (a b : ℕ) where
  v : ℕ
  hv_pos : 0 < v
  rooted : RootedGraph 1 v
  special : Fin v
  root_adj_special : rooted.graph.Adj (.inl 0) (.inr special)
  balanced_eq : b * v = a * rooted.edgeCount
  strict_balance : ∀ T : Finset (Fin v), T.Nonempty → T ≠ Finset.univ →
    (T.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (rooted.subEdgeCount T : ℝ) ≥ 1 / (b : ℝ)

private structure GraphH0 (a b v1 : ℕ) where
  v : ℕ
  hv_pos : 0 < v
  rooted : RootedGraph 2 v
  r1_nbr : Fin v
  r2_nbr : Fin v
  r1_adj : rooted.graph.Adj (.inl 0) (.inr r1_nbr)
  r2_adj : rooted.graph.Adj (.inl 1) (.inr r2_nbr)
  balanced_eq : b * v = a * rooted.edgeCount
  strict_balance : ∀ T : Finset (Fin v), T.Nonempty → T ≠ Finset.univ →
    (T.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (rooted.subEdgeCount T : ℝ) ≥ 1 / (b : ℝ)

/-- Product Bernoulli probability of an event A on subsets of a finite ground set E. -/
private noncomputable def bernoulliProb {α : Type*} [DecidableEq α]
    (E : Finset α) (p : ℝ) (A : Finset α → Prop) : ℝ :=
  ∑ S ∈ E.powerset, @ite ℝ (A S) (Classical.propDecidable (A S))
    (p ^ S.card * (1 - p) ^ (E.card - S.card)) 0

private lemma bernoulliProb_eq_sum_filter {α : Type*} [DecidableEq α]
    (E : Finset α) (p : ℝ) (A : Finset α → Prop) [DecidablePred A] :
    bernoulliProb E p A = ∑ S ∈ E.powerset.filter A, p ^ S.card * (1 - p) ^ (E.card - S.card) := by
  unfold bernoulliProb
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : A S <;> simp [h]

private lemma bernoulliProb_weight_nonneg {α : Type*} {E S : Finset α} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ p ^ S.card * (1 - p) ^ (E.card - S.card) :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

private lemma bernoulliProb_nonneg {α : Type*} [DecidableEq α]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset α → Prop) : 0 ≤ bernoulliProb E p A :=
  Finset.sum_nonneg fun _ _ => by split_ifs; exact bernoulliProb_weight_nonneg hp0 hp1; exact le_rfl

private lemma bernoulliProb_congr {α : Type*} [DecidableEq α]
    (E : Finset α) (p : ℝ) {A B : Finset α → Prop}
    (h : ∀ S ⊆ E, A S ↔ B S) : bernoulliProb E p A = bernoulliProb E p B := by
  unfold bernoulliProb
  refine Finset.sum_congr rfl fun S hS => ?_
  have hiff := h S (Finset.mem_powerset.mp hS)
  by_cases ha : A S <;> simp [ha, hiff.mp, mt hiff.mpr]

private lemma bernoulliProb_true {α : Type*} [DecidableEq α] (E : Finset α) (p : ℝ) :
    bernoulliProb E p (fun _ => True) = 1 := by
  induction E using Finset.induction_on with
  | empty => simp [bernoulliProb]
  | @insert e E he ih =>
    unfold bernoulliProb at ih ⊢
    simp only [if_true, Finset.powerset_insert] at ih ⊢
    rw [Finset.sum_union]
    · have hcard : (insert e E).card = E.card + 1 := Finset.card_insert_of_notMem he
      have h1 : ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ ((insert e E).card - S.card) =
          (1 - p) * ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hle : S.card ≤ E.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [hcard, show E.card + 1 - S.card = (E.card - S.card) + 1 by omega, pow_succ]; ring
      have h2 : ∑ S ∈ E.powerset.image (insert e),
            p ^ S.card * (1 - p) ^ ((insert e E).card - S.card) =
          p * ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hne : e ∉ S := fun hm => he (Finset.mem_powerset.mp hS hm)
          rw [Finset.card_insert_of_notMem hne, hcard, Nat.succ_sub_succ, pow_succ]; ring
        · intro S1 h1 S2 h2 heq
          have hn1 : e ∉ S1 := fun hm => he (Finset.mem_powerset.mp h1 hm)
          have hn2 : e ∉ S2 := fun hm => he (Finset.mem_powerset.mp h2 hm)
          have := congrArg (fun T => T.erase e) heq
          simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [Finset.mem_powerset, Finset.mem_image] at h1 h2
      rcases h2 with ⟨T, _, rfl⟩
      exact he (h1 (Finset.mem_insert_self e T))

private lemma bernoulliProb_false {α : Type*} [DecidableEq α] (E : Finset α) (p : ℝ) :
    bernoulliProb E p (fun _ => False) = 0 := by
  simp [bernoulliProb]

private lemma bernoulliProb_mono {α : Type*} [DecidableEq α] (E : Finset α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A B : Finset α → Prop}
    (h : ∀ S ⊆ E, A S → B S) : bernoulliProb E p A ≤ bernoulliProb E p B := by
  unfold bernoulliProb
  refine Finset.sum_le_sum fun S hS => ?_
  by_cases ha : A S
  · have hb : B S := h S (Finset.mem_powerset.mp hS) ha
    simp [ha, hb]
  · by_cases hb : B S
    · simp only [ha, hb, if_false, if_true]
      exact bernoulliProb_weight_nonneg hp0 hp1
    · simp [ha, hb]

private lemma bernoulliProb_le_one {α : Type*} [DecidableEq α] (E : Finset α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α → Prop) :
    bernoulliProb E p A ≤ 1 := by
  rw [← bernoulliProb_true E p]
  exact bernoulliProb_mono E hp0 hp1 (fun _ _ _ => trivial)

private lemma bernoulliProb_compl {α : Type*} [DecidableEq α] (E : Finset α) (p : ℝ)
    (A : Finset α → Prop) :
    bernoulliProb E p (fun S => ¬A S) = 1 - bernoulliProb E p A := by
  have hadd : bernoulliProb E p A + bernoulliProb E p (fun S => ¬A S) =
      bernoulliProb E p (fun _ => True) := by
    unfold bernoulliProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by by_cases h : A S <;> simp [h]
  rw [bernoulliProb_true] at hadd
  linarith

private lemma bernoulliProb_or_le {α : Type*} [DecidableEq α] (E : Finset α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : Finset α → Prop) :
    bernoulliProb E p (fun S => A S ∨ B S) ≤ bernoulliProb E p A + bernoulliProb E p B := by
  unfold bernoulliProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  have hw := bernoulliProb_weight_nonneg (E := E) (S := S) hp0 hp1
  by_cases ha : A S <;> by_cases hb : B S <;> simp [ha, hb, hw]

private lemma bernoulliProb_exists_le {α β : Type*} [DecidableEq α]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset β) (A : β → Finset α → Prop) :
    bernoulliProb E p (fun S => ∃ i ∈ I, A i S) ≤ ∑ i ∈ I, bernoulliProb E p (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [bernoulliProb_false]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    calc
      bernoulliProb E p (fun S => ∃ j ∈ insert i I, A j S)
          = bernoulliProb E p (fun S => A i S ∨ ∃ j ∈ I, A j S) :=
            bernoulliProb_congr E p fun S _ => by simp
      _ ≤ bernoulliProb E p (A i) + bernoulliProb E p (fun S => ∃ j ∈ I, A j S) :=
            bernoulliProb_or_le E hp0 hp1 _ _
      _ ≤ bernoulliProb E p (A i) + ∑ j ∈ I, bernoulliProb E p (A j) :=
            add_le_add_right ih _

/-- Splitting formula: peel off one element e ∈ E. -/
private lemma bernoulliProb_insert {α : Type*} [DecidableEq α]
    {e : α} {E : Finset α} (he : e ∉ E) (p : ℝ)
    (A : Finset α → Prop) :
    bernoulliProb (insert e E) p A =
      (1 - p) * bernoulliProb E p A + p * bernoulliProb E p (fun S => A (insert e S)) := by
  unfold bernoulliProb
  have hcard : (insert e E).card = E.card + 1 := Finset.card_insert_of_notMem he
  have hdisj : Disjoint E.powerset (E.powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [Finset.mem_powerset, Finset.mem_image] at h1 h2
    rcases h2 with ⟨T, _, rfl⟩
    exact he (h1 (Finset.mem_insert_self e T))
  rw [Finset.powerset_insert, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hle : S.card ≤ E.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
    by_cases ha : A S <;> simp only [ha, if_true, if_false, mul_zero]
    rw [hcard, show E.card + 1 - S.card = (E.card - S.card) + 1 by omega, pow_succ]; ring
  · rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hne : e ∉ S := fun hm => he (Finset.mem_powerset.mp hS hm)
      by_cases ha : A (insert e S) <;> simp only [ha, if_true, if_false, mul_zero]
      rw [Finset.card_insert_of_notMem hne, hcard, Nat.succ_sub_succ, pow_succ]; ring
    · intro S1 h1 S2 h2 heq
      have hn1 : e ∉ S1 := fun hm => he (Finset.mem_powerset.mp h1 hm)
      have hn2 : e ∉ S2 := fun hm => he (Finset.mem_powerset.mp h2 hm)
      have := congrArg (fun T => T.erase e) heq
      simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this

/-- Conditioning on a fixed subset Eon ⊆ S. -/
private lemma bernoulliProb_cond_subset {α : Type*} [DecidableEq α]
    (E Eon : Finset α) (hsub : Eon ⊆ E) (p : ℝ)
    (A : Finset α → Prop) :
    bernoulliProb E p (fun S => Eon ⊆ S ∧ A S) =
      p ^ Eon.card * bernoulliProb (E \ Eon) p (fun S => A (Eon ∪ S)) := by
  classical
  induction Eon using Finset.induction_on generalizing E A with
  | empty => simp
  | @insert e Eon he ih =>
    have heE : e ∈ E := hsub (Finset.mem_insert_self e Eon)
    have hEon_sub : Eon ⊆ E.erase e := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hx' => he (hx' ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
    have hE_eq : E = insert e (E.erase e) := (Finset.insert_erase heE).symm
    conv_lhs => rw [hE_eq]
    rw [bernoulliProb_insert (Finset.notMem_erase e E)]
    have hzero : bernoulliProb (E.erase e) p (fun S => insert e Eon ⊆ S ∧ A S) = 0 := by
      calc
        bernoulliProb (E.erase e) p (fun S => insert e Eon ⊆ S ∧ A S)
            = bernoulliProb (E.erase e) p (fun _ => False) :=
              bernoulliProb_congr _ _ fun S hS => by
                simp only [iff_false, not_and]
                intro h _
                exact Finset.notMem_erase e E (hS (h (Finset.mem_insert_self e Eon)))
        _ = 0 := bernoulliProb_false _ _
    rw [hzero, mul_zero, zero_add]
    have hsimp : bernoulliProb (E.erase e) p (fun S => insert e Eon ⊆ insert e S ∧ A (insert e S)) =
        bernoulliProb (E.erase e) p (fun S => Eon ⊆ S ∧ A (insert e S)) :=
      bernoulliProb_congr _ _ fun S _ => by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun x hx => (Finset.mem_insert.mp (h1 (Finset.mem_insert_of_mem hx))).resolve_left
            (fun hx' => he (hx' ▸ hx)), h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Finset.insert_subset_insert e h1, h2⟩
    rw [hsimp, ih (E.erase e) hEon_sub (fun S => A (insert e S))]
    rw [Finset.card_insert_of_notMem he, pow_succ]
    have hsdiff : E.erase e \ Eon = E \ insert e Eon := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    rw [hsdiff]
    have hcongr : bernoulliProb (E \ insert e Eon) p (fun S => A (insert e (Eon ∪ S))) =
        bernoulliProb (E \ insert e Eon) p (fun S => A (insert e Eon ∪ S)) :=
      bernoulliProb_congr _ _ fun S _ => by rw [Finset.insert_union]
    rw [hcongr]; ring

private lemma bernoulliProb_subset_eq {α : Type*} [DecidableEq α]
    (E F : Finset α) (hsub : F ⊆ E) (p : ℝ) :
    bernoulliProb E p (fun S => F ⊆ S) = p ^ F.card := by
  have := bernoulliProb_cond_subset E F hsub p (fun _ => True)
  simp only [and_true, bernoulliProb_true, mul_one] at this
  exact this

/-- Independence for two events supported on disjoint edge subsets. -/
private lemma bernoulliProb_indep_disjoint {α : Type*} [DecidableEq α]
    (E E1 E2 : Finset α) (h1 : E1 ⊆ E) (h2 : E2 ⊆ E) (hd : Disjoint E1 E2) (p : ℝ)
    (A B : Finset α → Prop)
    (hA : ∀ S, A S ↔ A (S ∩ E1)) (hB : ∀ S, B S ↔ B (S ∩ E2)) :
    bernoulliProb E p (fun S => A S ∧ B S) = bernoulliProb E p A * bernoulliProb E p B := by
  classical
  -- Reduce to E = E1 ∪ E2
  have hred : ∀ (E' F : Finset α) (hF : F ⊆ E') (C : Finset α → Prop),
      (∀ S, C S ↔ C (S ∩ F)) → bernoulliProb E' p C = bernoulliProb F p C := by
    intro E' F hF C hC
    have haux : ∀ (R : Finset α), Disjoint R F →
        bernoulliProb (R ∪ F) p C = bernoulliProb F p C := by
      intro R
      induction R using Finset.induction_on with
      | empty => intro _; simp
      | @insert e R he ih =>
        intro hdisj
        have heF : e ∉ F := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self e R)
        have hdisj' : Disjoint R F := Disjoint.mono_left (Finset.subset_insert e R) hdisj
        rw [Finset.insert_union, bernoulliProb_insert (by simp [he, heF])]
        have hsame : bernoulliProb (R ∪ F) p (fun S => C (insert e S)) =
            bernoulliProb (R ∪ F) p C :=
          bernoulliProb_congr _ _ fun S _ => by
            rw [hC (insert e S), hC S, Finset.insert_inter_of_notMem heF]
        rw [hsame, ih hdisj']; ring
    rw [show E' = (E' \ F) ∪ F from (Finset.sdiff_union_of_subset hF).symm]
    exact haux (E' \ F) disjoint_sdiff_self_left
  have hA_eq : bernoulliProb E p A = bernoulliProb E1 p A := hred E E1 h1 A hA
  have hB_eq : bernoulliProb E p B = bernoulliProb E2 p B := hred E E2 h2 B hB
  have hAB_eq : bernoulliProb E p (fun S => A S ∧ B S) =
      bernoulliProb (E1 ∪ E2) p (fun S => A S ∧ B S) :=
    hred E (E1 ∪ E2) (Finset.union_subset h1 h2) _ fun S => by
      rw [hA S, hB S, hA (S ∩ (E1 ∪ E2)), hB (S ∩ (E1 ∪ E2))]
      have h1i : S ∩ (E1 ∪ E2) ∩ E1 = S ∩ E1 := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left]
      have h2i : S ∩ (E1 ∪ E2) ∩ E2 = S ∩ E2 := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right]
      rw [h1i, h2i]
  rw [hA_eq, hB_eq, hAB_eq]
  clear h1 h2 hred hA_eq hB_eq hAB_eq E
  induction E1 using Finset.induction_on generalizing A with
  | empty =>
    rw [Finset.empty_union]
    have hconst : bernoulliProb ∅ p A = if A ∅ then 1 else 0 := by
      by_cases h0 : A ∅ <;> simp [bernoulliProb, h0]
    rw [hconst]
    by_cases h0 : A ∅
    · simp only [h0, ite_true, one_mul]
      exact bernoulliProb_congr _ _ fun S _ => by
        rw [hA S, Finset.inter_empty]; exact and_iff_right h0
    · simp only [h0, ite_false, zero_mul]
      calc
        bernoulliProb E2 p (fun S => A S ∧ B S)
            = bernoulliProb E2 p (fun _ => False) :=
              bernoulliProb_congr _ _ fun S _ => by
                rw [hA S, Finset.inter_empty]; exact iff_of_false (fun h => h0 h.1) id
        _ = 0 := bernoulliProb_false _ _
  | @insert e E1 he ih =>
    have he2 : e ∉ E2 := Finset.disjoint_left.mp hd (Finset.mem_insert_self e E1)
    have hd' : Disjoint E1 E2 := Disjoint.mono_left (Finset.subset_insert e E1) hd
    have hA_ins : ∀ S, A (insert e S) ↔ A (insert e (S ∩ E1)) := by
      intro S
      rw [hA (insert e S), hA (insert e (S ∩ E1))]
      have heq1 : insert e S ∩ insert e E1 = insert e (S ∩ E1) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
      have heq2 : insert e (S ∩ E1) ∩ insert e E1 = insert e (S ∩ E1) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
      rw [heq1, heq2]
    have hhe_u : e ∉ E1 ∪ E2 := by simp [he, he2]
    rw [Finset.insert_union, bernoulliProb_insert hhe_u, bernoulliProb_insert he]
    have hstep0_l : bernoulliProb (E1 ∪ E2) p (fun S => A S ∧ B S) =
        bernoulliProb (E1 ∪ E2) p (fun S => A (S ∩ E1) ∧ B S) :=
      bernoulliProb_congr _ _ fun S hS => by
        have hne : e ∉ S := fun hm => by
          have := hS hm
          simp [he, he2] at this
        have hEq : S ∩ insert e E1 = S ∩ E1 := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.resolve_left (fun hxe => hne (hxe ▸ hx))⟩,
                 fun ⟨hx, h⟩ => ⟨hx, Or.inr h⟩⟩
        rw [hA S, hEq]
    have hstep0_r : bernoulliProb E1 p A = bernoulliProb E1 p (fun S => A (S ∩ E1)) :=
      bernoulliProb_congr _ _ fun S hS => by
        have hne : e ∉ S := fun hm => he (hS hm)
        have hEq : S ∩ insert e E1 = S ∩ E1 := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.resolve_left (fun hxe => hne (hxe ▸ hx))⟩,
                 fun ⟨hx, h⟩ => ⟨hx, Or.inr h⟩⟩
        rw [hA S, hEq]
    have hstep1_l : bernoulliProb (E1 ∪ E2) p (fun S => A (insert e S) ∧ B (insert e S)) =
        bernoulliProb (E1 ∪ E2) p (fun S => A (insert e (S ∩ E1)) ∧ B S) :=
      bernoulliProb_congr _ _ fun S _ => by
        rw [hA_ins S, hB (insert e S), Finset.insert_inter_of_notMem he2, ← hB S]
    have hstep1_r : bernoulliProb E1 p (fun S => A (insert e S)) =
        bernoulliProb E1 p (fun S => A (insert e (S ∩ E1))) :=
      bernoulliProb_congr _ _ fun S _ => hA_ins S
    have hstep_ih1 : bernoulliProb (E1 ∪ E2) p (fun S => A (insert e (S ∩ E1)) ∧ B S) =
        bernoulliProb E1 p (fun S => A (insert e (S ∩ E1))) * bernoulliProb E2 p B :=
      ih hd' (fun S => A (insert e (S ∩ E1))) (fun S => by rw [Finset.inter_assoc, Finset.inter_self])
    have hstep_ih0 : bernoulliProb (E1 ∪ E2) p (fun S => A (S ∩ E1) ∧ B S) =
        bernoulliProb E1 p (fun S => A (S ∩ E1)) * bernoulliProb E2 p B :=
      ih hd' (fun S => A (S ∩ E1)) (fun S => by rw [Finset.inter_assoc, Finset.inter_self])
    rw [hstep0_l, hstep0_r, hstep1_l, hstep1_r, hstep_ih0, hstep_ih1]
    ring

/-- Restriction of bernoulliProb to a subset F ⊆ E when event A depends only on S ∩ F. -/
private lemma bernoulliProb_restrict {α : Type*} [DecidableEq α]
    (E F : Finset α) (hF : F ⊆ E) (p : ℝ) (A : Finset α → Prop)
    (hA : ∀ S, A S ↔ A (S ∩ F)) :
    bernoulliProb E p A = bernoulliProb F p A := by
  classical
  have haux : ∀ (R : Finset α), Disjoint R F →
      bernoulliProb (R ∪ F) p A = bernoulliProb F p A := by
    intro R
    induction R using Finset.induction_on with
    | empty => intro _; simp
    | @insert e R he ih =>
      intro hdisj
      have heF : e ∉ F := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self e R)
      have hdisj' : Disjoint R F := Disjoint.mono_left (Finset.subset_insert e R) hdisj
      rw [Finset.insert_union, bernoulliProb_insert (by simp [he, heF])]
      have hsame : bernoulliProb (R ∪ F) p (fun S => A (insert e S)) =
          bernoulliProb (R ∪ F) p A :=
        bernoulliProb_congr _ _ fun S _ => by
          rw [hA (insert e S), hA S, Finset.insert_inter_of_notMem heF]
      rw [hsame, ih hdisj']; ring
  rw [show E = (E \ F) ∪ F from (Finset.sdiff_union_of_subset hF).symm]
  exact haux (E \ F) disjoint_sdiff_self_left

/-- Independence for a finite family of events supported on pairwise disjoint blocks. -/
private lemma bernoulliProb_indep_family {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (I : Finset β) (blk : β → Finset α)
    (hsub : ∀ i ∈ I, blk i ⊆ E)
    (hdisj : (I : Set β).PairwiseDisjoint blk)
    (p : ℝ) (A : β → Finset α → Prop)
    (hsupp : ∀ i ∈ I, ∀ S, A i S ↔ A i (S ∩ blk i)) :
    bernoulliProb E p (fun S => ∀ i ∈ I, A i S) = ∏ i ∈ I, bernoulliProb E p (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [bernoulliProb_true]
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi]
    have hdisj_i : Disjoint (blk i) (I.biUnion blk) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (Finset.mem_insert_self i I) (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have hsub_I : I.biUnion blk ⊆ E := Finset.biUnion_subset.mpr fun j hj => hsub j (Finset.mem_insert_of_mem hj)
    have hsupp_I : ∀ S, (∀ j ∈ I, A j S) ↔ (∀ j ∈ I, A j (S ∩ I.biUnion blk)) := by
      intro S
      refine forall₂_congr fun j hj => ?_
      rw [hsupp j (Finset.mem_insert_of_mem hj) S,
          hsupp j (Finset.mem_insert_of_mem hj) (S ∩ I.biUnion blk),
          Finset.inter_assoc,
          Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem blk hj)]
    calc
      bernoulliProb E p (fun S => ∀ j ∈ insert i I, A j S)
          = bernoulliProb E p (fun S => A i S ∧ ∀ j ∈ I, A j S) :=
            bernoulliProb_congr E p fun S _ => by simp
      _ = bernoulliProb E p (A i) * bernoulliProb E p (fun S => ∀ j ∈ I, A j S) :=
            bernoulliProb_indep_disjoint E (blk i) (I.biUnion blk)
              (hsub i (Finset.mem_insert_self i I)) hsub_I hdisj_i p
              (A i) (fun S => ∀ j ∈ I, A j S)
              (hsupp i (Finset.mem_insert_self i I)) hsupp_I
      _ = bernoulliProb E p (A i) * ∏ j ∈ I, bernoulliProb E p (A j) := by
            rw [ih (fun j hj => hsub j (Finset.mem_insert_of_mem hj))
                   (hdisj.subset (Finset.subset_insert i I))
                   (fun j hj => hsupp j (Finset.mem_insert_of_mem hj))]

/-- Increasing and decreasing event predicates. -/
private def IsIncreasing {α : Type*} (A : Finset α → Prop) : Prop :=
  ∀ S T, S ⊆ T → A S → A T

private def IsDecreasing {α : Type*} (D : Finset α → Prop) : Prop :=
  ∀ S T, S ⊆ T → D T → D S

/-- Harris's (FKG) inequality for two increasing events under product Bernoulli measure. -/

private lemma bernoulliProb_harris_inc_dec (hH3 : H3) {α : Type} [DecidableEq α]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {U D : Finset α → Prop}
    (hU : IsIncreasing U) (hD : IsDecreasing D) :
    bernoulliProb E p (fun S => U S ∧ D S) ≤ bernoulliProb E p U * bernoulliProb E p D := by
  have h := hH3.1 E p hp0 hp1 U D hU hD
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · unfold bernoulliProb
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h1 : U S <;> by_cases h2 : D S <;> simp [h1, h2]
  · congr 1 <;> (unfold bernoulliProb; refine Finset.sum_congr rfl fun S _ => ?_; split_ifs <;> rfl)

private lemma bernoulliProb_harris_inc (hH3 : H3) {α : Type} [DecidableEq α]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A B : Finset α → Prop}
    (hA : IsIncreasing A) (hB : IsIncreasing B) :
    bernoulliProb E p A * bernoulliProb E p B ≤ bernoulliProb E p (fun S => A S ∧ B S) := by
  have hD : IsDecreasing (fun S => ¬B S) := fun S T hST hnt ht => hnt (hB S T hST ht)
  have h := bernoulliProb_harris_inc_dec hH3 E hp0 hp1 hA hD
  rw [bernoulliProb_compl E p B] at h
  have hsplit : bernoulliProb E p (fun S => A S ∧ B S) +
      bernoulliProb E p (fun S => A S ∧ ¬B S) = bernoulliProb E p A := by
    unfold bernoulliProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by by_cases ha : A S <;> by_cases hb : B S <;> simp [ha, hb]
  linarith

private lemma bernoulliProb_harris_dec_prod (hH3 : H3) {α β : Type} [DecidableEq α]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset β) (D : β → Finset α → Prop)
    (hD : ∀ i ∈ I, IsDecreasing (D i)) :
    ∏ i ∈ I, bernoulliProb E p (D i) ≤ bernoulliProb E p (fun S => ∀ i ∈ I, D i S) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [bernoulliProb_true]
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi]
    have hD1 : IsDecreasing (D i) := hD i (Finset.mem_insert_self i I)
    have hD2 : IsDecreasing (fun S => ∀ j ∈ I, D j S) :=
      fun S T hST h j hj => hD j (Finset.mem_insert_of_mem hj) S T hST (h j hj)
    have hpair : bernoulliProb E p (D i) * bernoulliProb E p (fun S => ∀ j ∈ I, D j S) ≤
        bernoulliProb E p (fun S => D i S ∧ ∀ j ∈ I, D j S) := by
      have hinc := bernoulliProb_harris_inc hH3 E hp0 hp1
        (A := fun S => ¬D i S) (B := fun S => ¬∀ j ∈ I, D j S)
        (fun S T hST h1 h2 => h1 (hD1 S T hST h2))
        (fun S T hST h1 h2 => h1 (hD2 S T hST h2))
      rw [bernoulliProb_compl, bernoulliProb_compl] at hinc
      have heq_compl : bernoulliProb E p (fun S => ¬D i S ∧ ¬∀ j ∈ I, D j S) =
          1 - bernoulliProb E p (fun S => D i S ∨ ∀ j ∈ I, D j S) := by
        rw [← bernoulliProb_compl]
        exact bernoulliProb_congr E p fun S _ => by tauto
      have hinc_or : bernoulliProb E p (fun S => D i S ∨ ∀ j ∈ I, D j S) +
          bernoulliProb E p (fun S => D i S ∧ ∀ j ∈ I, D j S) =
          bernoulliProb E p (D i) + bernoulliProb E p (fun S => ∀ j ∈ I, D j S) := by
        unfold bernoulliProb
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => by
          by_cases h1 : D i S <;> by_cases h2 : (∀ j ∈ I, D j S) <;> simp [h1, h2]
      rw [heq_compl] at hinc
      linarith
    calc
      bernoulliProb E p (D i) * ∏ j ∈ I, bernoulliProb E p (D j)
          ≤ bernoulliProb E p (D i) * bernoulliProb E p (fun S => ∀ j ∈ I, D j S) :=
            mul_le_mul_of_nonneg_left (ih fun j hj => hD j (Finset.mem_insert_of_mem hj))
              (bernoulliProb_nonneg E hp0 hp1 _)
      _ ≤ bernoulliProb E p (fun S => D i S ∧ ∀ j ∈ I, D j S) := hpair
      _ = bernoulliProb E p (fun S => ∀ j ∈ insert i I, D j S) :=
            bernoulliProb_congr E p fun S _ => by simp

/-- Harris lower bound for avoiding a family of edge-sets F ⊆ E. -/
private lemma bernoulliProb_no_copy_lower (hH3 : H3) {α : Type} [DecidableEq α]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Fset : Finset (Finset α)) (hsub : ∀ F ∈ Fset, F ⊆ E)
    (hhalf : ∀ F ∈ Fset, p ^ F.card ≤ 1 / 2)
    {mu : ℝ} (hmu : ∑ F ∈ Fset, p ^ F.card ≤ mu) :
    Real.exp (-2 * mu) ≤ bernoulliProb E p (fun S => ∀ F ∈ Fset, ¬F ⊆ S) := by
  have h1 : ∏ F ∈ Fset, (1 - p ^ F.card) ≤
      bernoulliProb E p (fun S => ∀ F ∈ Fset, ¬F ⊆ S) := by
    calc
      ∏ F ∈ Fset, (1 - p ^ F.card)
          = ∏ F ∈ Fset, bernoulliProb E p (fun S => ¬F ⊆ S) := by
            refine Finset.prod_congr rfl fun F hF => ?_
            rw [bernoulliProb_compl, bernoulliProb_subset_eq E F (hsub F hF) p]
      _ ≤ bernoulliProb E p (fun S => ∀ F ∈ Fset, ¬F ⊆ S) :=
            bernoulliProb_harris_dec_prod hH3 E hp0 hp1 Fset _ (fun F _ S T hST hnt hs => hnt (hs.trans hST))
  have h2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp (-2 * x) ≤ 1 - x := by
    intro x hx0 hx1
    have hpos : 0 < 1 - x := by linarith
    have hmul : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
    have hmul2 : 1 ≤ Real.exp (2 * x) * (1 - x) :=
      le_trans hmul (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * x)]) hpos.le)
    have heq : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-2 * x)]
  calc
    Real.exp (-2 * mu) ≤ Real.exp (-2 * ∑ F ∈ Fset, p ^ F.card) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = ∏ F ∈ Fset, Real.exp (-2 * p ^ F.card) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ F ∈ Fset, (1 - p ^ F.card) :=
      Finset.prod_le_prod (fun F _ => (Real.exp_pos _).le)
        (fun F hF => h2 (p ^ F.card) (pow_nonneg hp0 _) (hhalf F hF))
    _ ≤ bernoulliProb E p (fun S => ∀ F ∈ Fset, ¬F ⊆ S) := h1

/-- Disjoint occurrence (box product) of two events. -/
private def disjointOcc {α : Type*} [DecidableEq α]
    (A B : Finset α → Prop) (S : Finset α) : Prop :=
  ∃ S1 S2 : Finset α, Disjoint S1 S2 ∧ S1 ⊆ S ∧ S2 ⊆ S ∧ A S1 ∧ B S2

/-- Auxiliary probability for the van den Berg-Kesten duplication induction. -/
private noncomputable def bkSplitProb {α : Type*} [DecidableEq α]
    (Eshared Edup : Finset α) (p : ℝ) (A B : Finset α → Prop) : ℝ :=
  ∑ S1 ∈ Edup.powerset, ∑ S2 ∈ Edup.powerset,
    (p ^ S1.card * (1 - p) ^ (Edup.card - S1.card)) *
    (p ^ S2.card * (1 - p) ^ (Edup.card - S2.card)) *
    bernoulliProb Eshared p (fun T =>
      ∃ T1 T2 : Finset α, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2))

/-- van den Berg-Kesten (BK) inequality for two increasing events under product Bernoulli measure. -/
private def disjointOccFamily {α β : Type*} [DecidableEq α]
    (I : Finset β) (A : β → Finset α → Prop) (S : Finset α) : Prop :=
  ∃ f : β → Finset α,
    (I : Set β).PairwiseDisjoint f ∧ (∀ i ∈ I, f i ⊆ S) ∧ (∀ i ∈ I, A i (f i))

/-- Iterated BK inequality for a finite family of increasing events. -/

private lemma bernoulliProb_bk_finset (hH3 : H3) {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset β) (A : β → Finset α → Prop)
    (hA : ∀ i ∈ I, IsIncreasing (A i)) :
    bernoulliProb E p (disjointOccFamily I A) ≤ ∏ i ∈ I, bernoulliProb E p (A i) := by
  have h := hH3.2.1 E p hp0 hp1 I A hA
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · unfold bernoulliProb disjointOccFamily
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hq : ∃ f : β → Finset α, (I : Set β).PairwiseDisjoint f ∧ (∀ i ∈ I, f i ⊆ S) ∧ ∀ i ∈ I, A i (f i)
    · rw [if_pos hq]
    · rw [if_neg hq]
  · refine Finset.prod_congr rfl fun i _ => ?_
    unfold bernoulliProb
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hq : A i S <;> simp [hq]

private lemma erdos_rado_sunflower (hH3 : H3) {α : Type} [DecidableEq α]
    (r k : ℕ) (hk : 2 ≤ k) (F : Finset (Finset α))
    (hsz : ∀ A ∈ F, A.card ≤ r) (hcard : Nat.factorial r * (k - 1) ^ r < F.card) :
    ∃ (C : Finset α) (S : Finset (Finset α)),
      S ⊆ F ∧ S.card = k ∧
      (∀ A ∈ S, C ⊆ A) ∧
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint (A \ C) (B \ C)) :=
  hH3.2.2 r k hk F hsz hcard

private def offDiagPairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e : Sym2 (Fin n) => ¬e.IsDiag)

private lemma mem_offDiagPairs {n : ℕ} (e : Sym2 (Fin n)) :
    e ∈ offDiagPairs n ↔ ¬e.IsDiag := by
  simp [offDiagPairs]

private lemma card_offDiagPairs (n : ℕ) : (offDiagPairs n).card = n.choose 2 := by
  have h1 : (offDiagPairs n : Set (Sym2 (Fin n))) = Sym2.diagSetᶜ := by
    ext e
    simp only [Finset.mem_coe, mem_offDiagPairs, Set.mem_compl_iff]
    induction e using Sym2.ind with
    | _ x y => simp [Sym2.diagSet, Sym2.isDiag_iff_proj_eq]
  have h2 := Sym2.card_diagSet_compl (α := Fin n)
  have h3 : (offDiagPairs n).card = Fintype.card (offDiagPairs n : Set (Sym2 (Fin n))) := by
    simp
  rw [h3, Fintype.card_congr (Equiv.setCongr h1), h2, Fintype.card_fin]

/-- Exact bridge from sparseRandomGraph to bernoulliProb on offDiagPairs n. -/
private lemma sparseRandomGraph_eq_bernoulliProb (n : ℕ) (alpha : ℝ) (halpha : 0 < alpha)
    (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    sparseRandomGraph n alpha halpha {G | P G} =
      ENNReal.ofReal (bernoulliProb (offDiagPairs n) ((n : ℝ) ^ (-alpha))
        (fun S => P (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))))) := by
  classical
  set p := sparseProbability n alpha halpha
  have hp_val : (p : ℝ) = (n : ℝ) ^ (-alpha) := rfl
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hmeas_sing : ∀ G : SimpleGraph (Fin n), MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
    intro G
    have hs : ({G} : Set (SimpleGraph (Fin n))) =
        ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
      exact ⟨fun h u v => by rw [h], fun h => by ext u v; exact h u v⟩
    rw [hs]
    refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
    have hfun : Measurable (fun H : SimpleGraph (Fin n) => H.Adj u v) :=
      (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
    by_cases hadj : G.Adj u v
    · convert hfun (MeasurableSet.singleton True) using 1
      ext H; simp [hadj]
    · convert hfun (MeasurableSet.singleton False) using 1
      ext H; simp [hadj]
  have hmeas_sum : sparseRandomGraph n alpha halpha {G | P G} =
      ∑ G ∈ Finset.univ.filter P, sparseRandomGraph n alpha halpha {G} := by
    have hs : ({G : SimpleGraph (Fin n) | P G}) =
        ⋃ G ∈ (Finset.univ.filter P), ({G} : Set (SimpleGraph (Fin n))) := by
      ext G; simp
    rw [hs, measure_biUnion_finset]
    · intro G1 _ G2 _ hne; simp [hne]
    · intro G _; exact hmeas_sing G
  rw [hmeas_sum]
  have hterm : ∀ G : SimpleGraph (Fin n),
      sparseRandomGraph n alpha halpha {G} =
      ENNReal.ofReal ((p : ℝ) ^ G.edgeFinset.card *
        (1 - (p : ℝ)) ^ ((offDiagPairs n).card - G.edgeFinset.card)) := by
    intro G
    rw [sparseRandomGraph, SimpleGraph.binomialRandom_singleton]
    have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hncard, Nat.card_eq_fintype_card, Fintype.card_fin, ← card_offDiagPairs n]
    rw [ENNReal.ofReal_mul (pow_nonneg hp0 _), ENNReal.ofReal_pow hp0,
        ENNReal.ofReal_pow (by linarith)]
    rw [ENNReal.ofReal_eq_coe_nnreal hp0, ENNReal.ofReal_eq_coe_nnreal (by linarith)]
    rfl
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun G _ => bernoulliProb_weight_nonneg hp0 hp1)]
  congr 1
  rw [← hp_val, bernoulliProb_eq_sum_filter]
  refine Finset.sum_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_ ?_
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro e he
      rw [mem_offDiagPairs]
      exact G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)
    · simpa [G.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet] using hG
  · intro G1 _ G2 _ heq
    have hset : G1.edgeSet = G2.edgeSet := by
      rw [← G1.coe_edgeFinset, ← G2.coe_edgeFinset, heq]
    exact SimpleGraph.edgeSet_inj.mp hset
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    refine ⟨SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hS.2
    · rw [← Finset.coe_inj, SimpleGraph.coe_edgeFinset]
      refine Set.ext fun e => ?_
      induction e using Sym2.ind with
      | _ u w =>
        rw [SimpleGraph.mem_edgeSet]
        change (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Adj u w ↔ s(u, w) ∈ S
        rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
        constructor
        · exact And.left
        · intro he
          have hnd : ¬(s(u, w) : Sym2 (Fin n)).IsDiag := (mem_offDiagPairs s(u, w)).mp (hS.1 he)
          exact ⟨he, by simpa [Sym2.isDiag_iff_proj_eq] using hnd⟩
  · intro G _; rfl

/-- Chebyshev's inequality for a non-negative real random variable X on bernoulliProb. -/
private lemma bernoulliProb_chebyshev_zero {α : Type*} [DecidableEq α]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : Finset α → ℝ) (hX_nonneg : ∀ S, 0 ≤ X S)
    (hmean_pos : 0 < ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * X S) :
    let mu := ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * X S
    let ex2 := ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * (X S) ^ 2
    bernoulliProb E p (fun S => X S = 0) ≤ (ex2 - mu ^ 2) / mu ^ 2 := by
  classical
  intro mu ex2
  have hvar : ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * (X S - mu) ^ 2 =
      ex2 - mu ^ 2 := by
    have hsum1 : ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) = 1 := by
      simpa [bernoulliProb] using bernoulliProb_true E p
    have hexp : ∀ S, p ^ S.card * (1 - p) ^ (E.card - S.card) * (X S - mu) ^ 2 =
        p ^ S.card * (1 - p) ^ (E.card - S.card) * (X S) ^ 2 -
        2 * mu * (p ^ S.card * (1 - p) ^ (E.card - S.card) * X S) +
        mu ^ 2 * (p ^ S.card * (1 - p) ^ (E.card - S.card)) := fun S => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1]
    change ex2 - 2 * mu * mu + mu ^ 2 * 1 = ex2 - mu ^ 2
    ring
  have hmarkov : mu ^ 2 * bernoulliProb E p (fun S => X S = 0) ≤
      ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * (X S - mu) ^ 2 := by
    rw [bernoulliProb_eq_sum_filter, Finset.mul_sum]
    calc
      ∑ S ∈ E.powerset.filter (fun S => X S = 0),
          mu ^ 2 * (p ^ S.card * (1 - p) ^ (E.card - S.card))
          = ∑ S ∈ E.powerset.filter (fun S => X S = 0),
              p ^ S.card * (1 - p) ^ (E.card - S.card) * (X S - mu) ^ 2 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [(Finset.mem_filter.mp hS).2]; ring
      _ ≤ ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * (X S - mu) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
              mul_nonneg (bernoulliProb_weight_nonneg hp0 hp1) (sq_nonneg _)
  rw [hvar] at hmarkov
  exact (le_div_iff₀ (sq_pos_of_pos hmean_pos)).mpr (by linarith)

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

private lemma isRootedCopy_mkGraph_iff {r v n : ℕ} (H : RootedGraph r v)
    (S : Finset (Sym2 (Fin n))) (f : Fin r ⊕ Fin v ↪ Fin n) :
    IsRootedCopy H (mkGraph S) f ↔ rootedCopyEdges H f ⊆ S := by
  constructor
  · intro hcopy e he
    rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
    induction e0 using Sym2.ind with
    | _ x y =>
      have hadj : H.graph.Adj x y := H.graph.mem_edgeFinset.mp he0
      simp only [Sym2.map_pair_eq]
      exact ((mkGraph_adj S (f x) (f y)).mp (hcopy x y hadj)).1
  · intro hsub x y hadj
    rw [mkGraph_adj]
    refine ⟨hsub ?_, fun heq => H.graph.ne_of_adj hadj (f.injective heq)⟩
    exact Finset.mem_image.mpr ⟨s(x, y), H.graph.mem_edgeFinset.mpr hadj, by simp⟩

/-- Edges of a copy f whose endpoints both lie in f(inl '' univ ∪ inr '' T) have card = subEdgeCount T. -/
private lemma card_rootedCopyEdges_in_sub {r v n : ℕ} (H : RootedGraph r v)
    (f : Fin r ⊕ Fin v ↪ Fin n) (T : Finset (Fin v)) :
    let Vsub : Finset (Fin n) :=
      (Finset.univ.image (fun i : Fin r => f (.inl i))) ∪ (T.image (fun u : Fin v => f (.inr u)))
    ((rootedCopyEdges H f).filter (fun e => ∀ w ∈ e, w ∈ Vsub)).card = H.subEdgeCount T := by
  classical
  intro Vsub
  have hmem_iff : ∀ x : Fin r ⊕ Fin v, f x ∈ Vsub ↔
      match x with
      | .inl _ => True
      | .inr u => u ∈ T := by
    intro x
    cases x with
    | inl i =>
      simp only [Vsub, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      left; exact ⟨i, rfl⟩
    | inr u =>
      simp only [Vsub, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, hi⟩ | ⟨u', hu', heq⟩)
        · cases f.injective hi
        · have : u' = u := Sum.inr.inj (f.injective heq)
          rwa [← this]
      · intro hu; right; exact ⟨u, hu, rfl⟩
  unfold RootedGraph.subEdgeCount rootedCopyEdges
  have hbij : ((H.graph.edgeFinset.image (Sym2.map f)).filter (fun e => ∀ w ∈ e, w ∈ Vsub)) =
      (H.graph.edgeFinset.filter (fun e => ∀ x ∈ e, match x with
        | .inl _ => True
        | .inr u => u ∈ T)).image (Sym2.map f) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e0, he0, rfl⟩, hall⟩
      refine ⟨e0, ⟨he0, fun x hx => ?_⟩, rfl⟩
      have hfx : f x ∈ Sym2.map f e0 := Sym2.mem_map.mpr ⟨x, hx, rfl⟩
      exact (hmem_iff x).mp (hall (f x) hfx)
    · rintro ⟨e0, ⟨he0, hall⟩, rfl⟩
      refine ⟨⟨e0, he0, rfl⟩, fun w hw => ?_⟩
      rcases Sym2.mem_map.mp hw with ⟨x, hx, rfl⟩
      exact (hmem_iff x).mpr (hall x hx)
  rw [hbij, Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]
  congr 1
  ext e
  simp only [Finset.mem_filter]

/-- Lower bound on the number of edges of a copy f that have at least one endpoint outside a set W
(assuming f maps all roots into W or we restrict to interior T := {u | f(inr u) ∈ W}). -/
private lemma card_rootedCopyEdges_sdiff_ge {r v n : ℕ} (H : RootedGraph r v)
    (f : Fin r ⊕ Fin v ↪ Fin n) (W : Finset (Fin n)) (E0 : Finset (Sym2 (Fin n)))
    (hE0_in_W : ∀ e ∈ E0, ∀ w ∈ e, w ∈ W) :
    let T : Finset (Fin v) := Finset.univ.filter (fun u => f (.inr u) ∈ W)
    H.edgeCount - H.subEdgeCount T ≤ (rootedCopyEdges H f \ E0).card := by
  classical
  intro T
  let Vsub : Finset (Fin n) :=
    (Finset.univ.image (fun i : Fin r => f (.inl i))) ∪ (T.image (fun u : Fin v => f (.inr u)))
  have hinter_sub : (rootedCopyEdges H f ∩ E0) ⊆
      (rootedCopyEdges H f).filter (fun e => ∀ w ∈ e, w ∈ Vsub) := by
    intro e he
    have he1 := (Finset.mem_inter.mp he).1
    have he2 := (Finset.mem_inter.mp he).2
    refine Finset.mem_filter.mpr ⟨he1, fun w hw => ?_⟩
    have hwW : w ∈ W := hE0_in_W e he2 w hw
    rcases Finset.mem_image.mp he1 with ⟨e0, _, rfl⟩
    rcases Sym2.mem_map.mp hw with ⟨x, _, rfl⟩
    cases x with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    | inr u =>
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hwW⟩
  have hle_inter : (rootedCopyEdges H f ∩ E0).card ≤ H.subEdgeCount T := by
    rw [← card_rootedCopyEdges_in_sub H f T]
    exact Finset.card_le_card hinter_sub
  have hsum : (rootedCopyEdges H f \ E0).card + (rootedCopyEdges H f ∩ E0).card =
      (rootedCopyEdges H f).card := Finset.card_sdiff_add_card_inter _ _
  rw [card_rootedCopyEdges H f] at hsum
  omega

/-- Copies of H1 and H0 inside G. -/
private def IsCopyH1 {a b n : ℕ} (H1 : GraphH1 a b) (G : SimpleGraph (Fin n))
    (f : Fin 1 ⊕ Fin H1.v ↪ Fin n) : Prop :=
  IsRootedCopy H1.rooted G f

private def IsCopyH0 {a b v1 n : ℕ} (H0 : GraphH0 a b v1) (G : SimpleGraph (Fin n))
    (f : Fin 2 ⊕ Fin H0.v ↪ Fin n) : Prop :=
  IsRootedCopy H0.rooted G f

private def R1 {a b n : ℕ} (H1 : GraphH1 a b) (G : SimpleGraph (Fin n)) (y v : Fin n) : Prop :=
  ∃ f : Fin 1 ⊕ Fin H1.v ↪ Fin n, IsCopyH1 H1 G f ∧ f (.inl 0) = y ∧ f (.inr H1.special) = v

private noncomputable def B1 {a b n : ℕ} (H1 : GraphH1 a b) (G : SimpleGraph (Fin n))
    (y : Fin n) : Finset (Fin n) :=
  letI := Classical.decPred (R1 H1 G y)
  Finset.univ.filter (R1 H1 G y)

private lemma mem_B1 {a b n : ℕ} (H1 : GraphH1 a b) (G : SimpleGraph (Fin n)) (y v : Fin n) :
    v ∈ B1 H1 G y ↔ R1 H1 G y v := by
  classical
  simp [B1]

/-- Symmetric H0-adjacency relation EStar. -/
private def EStar {a b v1 n : ℕ} (H0 : GraphH0 a b v1) (G : SimpleGraph (Fin n))
    (u v : Fin n) : Prop :=
  (∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n, IsCopyH0 H0 G f ∧ f (.inl 0) = u ∧ f (.inl 1) = v) ∨
  (∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n, IsCopyH0 H0 G f ∧ f (.inl 0) = v ∧ f (.inl 1) = u)

private lemma EStar_symm {a b v1 n : ℕ} (H0 : GraphH0 a b v1) (G : SimpleGraph (Fin n))
    {u v : Fin n} (h : EStar H0 G u v) : EStar H0 G v u :=
  h.symm

/-- Length-L directed R1-chain. -/
private def R1Chain {a b n : ℕ} (H1 : GraphH1 a b) : ℕ → SimpleGraph (Fin n) → Fin n → Fin n → Prop
  | 0, _, x, y => x = y
  | L + 1, G, x, y => ∃ z : Fin n, R1 H1 G x z ∧ R1Chain H1 L G z y

/-- y has a unique R1-neighbor (|B1 y| = 1). -/
private def IsSingleton {a b n : ℕ} (H1 : GraphH1 a b) (G : SimpleGraph (Fin n)) (y : Fin n) : Prop :=
  ∃ u : Fin n, R1 H1 G y u ∧ ∀ u' : Fin n, R1 H1 G y u' → u' = u

/-- B1(y') encodes the full power set of a finite set S via EStar. -/
private def IsPowerStepOn {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (y' : Fin n) : Prop :=
  (∀ z1 z2 : Fin n, R1 H1 G y' z1 → R1 H1 G y' z2 → z1 ≠ z2 →
    ∃ u ∈ S, ¬(EStar H0 G z1 u ↔ EStar H0 G z2 u)) ∧
  (∃ z : Fin n, R1 H1 G y' z ∧ ∀ u ∈ S, ¬EStar H0 G z u) ∧
  (∀ z u0 : Fin n, R1 H1 G y' z → u0 ∈ S →
    ∃ z' : Fin n, R1 H1 G y' z' ∧ EStar H0 G z' u0 ∧
      ∀ u ∈ S, u ≠ u0 → (EStar H0 G z' u ↔ EStar H0 G z u))

/-- B1(y') encodes the full power set of B1(y) via EStar. -/
private def IsPowerStep {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (G : SimpleGraph (Fin n)) (y y' : Fin n) : Prop :=
  (∀ z1 z2 : Fin n, R1 H1 G y' z1 → R1 H1 G y' z2 → z1 ≠ z2 →
    ∃ u : Fin n, R1 H1 G y u ∧ ¬(EStar H0 G z1 u ↔ EStar H0 G z2 u)) ∧
  (∃ z : Fin n, R1 H1 G y' z ∧ ∀ u : Fin n, R1 H1 G y u → ¬EStar H0 G z u) ∧
  (∀ z u0 : Fin n, R1 H1 G y' z → R1 H1 G y u0 →
    ∃ z' : Fin n, R1 H1 G y' z' ∧ EStar H0 G z' u0 ∧
      ∀ u : Fin n, R1 H1 G y u → u ≠ u0 → (EStar H0 G z' u ↔ EStar H0 G z u))

private lemma isPowerStep_iff_on {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (G : SimpleGraph (Fin n)) (y y' : Fin n) :
    IsPowerStep H1 H0 G y y' ↔ IsPowerStepOn H1 H0 G (B1 H1 G y) y' := by
  simp only [IsPowerStep, IsPowerStepOn, mem_B1]

/-- No vertex y' encodes the power set of B1(y). -/
private def NoNextLevel {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (G : SimpleGraph (Fin n)) (y : Fin n) : Prop :=
  ¬∃ y' : Fin n, IsPowerStep H1 H0 G y y'

/-- Valid power-set tower encoded inside I(x) = {y | R1Chain L x y}. -/
private def ValidTower {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (L : ℕ) (G : SimpleGraph (Fin n)) (x w_even y_start y_end : Fin n) : Prop :=
  R1Chain H1 L G x y_start ∧
  R1Chain H1 L G x y_end ∧
  IsSingleton H1 G y_start ∧
  NoNextLevel H1 H0 G y_end ∧
  EStar H0 G w_even y_start ∧
  (∀ y : Fin n, R1Chain H1 L G x y → y ≠ y_end →
    ∃ y' : Fin n, R1Chain H1 L G x y' ∧ IsPowerStep H1 H0 G y y') ∧
  (∀ y y' : Fin n, R1Chain H1 L G x y → R1Chain H1 L G x y' →
    IsPowerStep H1 H0 G y y' → (EStar H0 G w_even y' ↔ ¬EStar H0 G w_even y))

/-
### Module 3B: Power-Law, Balance, and Counting Helpers
-/

private lemma four_pow_le_factorial : ∀ {m : ℕ}, 9 ≤ m → 4 ^ m ≤ m.factorial
  | 9, _ => by norm_num
  | m + 1, hm => by
    by_cases h9 : m = 8
    · subst h9; norm_num
    · have hm9 : 9 ≤ m := by omega
      have ih := four_pow_le_factorial hm9
      calc 4 ^ (m + 1) = 4 * 4 ^ m := by ring
        _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul (by omega) ih
        _ = (m + 1).factorial := (Nat.factorial_succ m).symm

private lemma rpow_balance_eq {a b v e n : ℕ} (hb : 1 ≤ b) (hbal : b * v = a * e) (hn : 1 ≤ n) :
    ((n : ℝ) ^ (-(a : ℝ) / (b : ℝ))) ^ e = (n : ℝ) ^ (-(v : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
  congr 1
  have hbal_r : (b : ℝ) * (v : ℝ) = (a : ℝ) * (e : ℝ) := by exact_mod_cast hbal
  field_simp [hb_pos.ne']
  linarith

private lemma rpow_strict_balance_le {a b v e t s n : ℕ} (hb : 1 ≤ b)
    (hbal : b * v = a * e) (hn : 1 ≤ n) (ht_le : t ≤ v) (hs_le : s ≤ e)
    (hstrict : (t : ℝ) - ((a : ℝ) / (b : ℝ)) * (s : ℝ) ≥ 1 / (b : ℝ)) :
    (n : ℝ) ^ (v - t) * ((n : ℝ) ^ (-(a : ℝ) / (b : ℝ))) ^ (e - s) ≤
      (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [← Real.rpow_natCast (n : ℝ) (v - t), ← Real.rpow_natCast ((n : ℝ) ^ _),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
  refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
  have hvt : ((v - t : ℕ) : ℝ) = (v : ℝ) - (t : ℝ) := Nat.cast_sub ht_le
  have hes : ((e - s : ℕ) : ℝ) = (e : ℝ) - (s : ℝ) := Nat.cast_sub hs_le
  have hbal_r : (b : ℝ) * (v : ℝ) = (a : ℝ) * (e : ℝ) := by exact_mod_cast hbal
  rw [hvt, hes]
  have h1 : (v : ℝ) - (t : ℝ) + -(a : ℝ) / (b : ℝ) * ((e : ℝ) - (s : ℝ)) =
      -((t : ℝ) - (a : ℝ) / (b : ℝ) * (s : ℝ)) := by
    field_simp [hb_pos.ne']; linarith
  rw [h1]
  have h2 : -(1 : ℝ) / (b : ℝ) = -(1 / (b : ℝ)) := by ring
  rw [h2]; linarith

private lemma rpow_neg_div_le_one {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(a : ℝ) / (b : ℝ)) ≤ 1 := by
  refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) ?_
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb_pos.le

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
private lemma card_omegaEdges {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n)
    (hdisj : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U) :
    (omegaEdges H1 H0 P φ hdisj).card =
      P.numChild * H1.rooted.edgeCount + P.posH0.card * H0.rooted.edgeCount := by
  have h1_mem_range : ∀ (c : Fin P.numChild) (z : Fin 1 ⊕ Fin H1.v),
      ∃ x : Fin (P.numRoot + P.numChild) ⊕ (Fin P.numChild × H1NonSpec H1),
        h1MapOf H1 H0 P φ c z = φ (match x with | .inl v => .inl v | .inr p => .inr (.inl p)) := by
    intro c z; cases z with
    | inl _ => exact ⟨.inl (P.parent c), rfl⟩
    | inr u =>
      by_cases hu : u = H1.special
      · subst hu; exact ⟨.inl (P.childIdx c), h1MapOf_inr_spec H1 H0 P φ c⟩
      · exact ⟨.inr (c, ⟨u, hu⟩), h1MapOf_inr_ne H1 H0 P φ c hu⟩
  have h1_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.numChild))
      (fun c => rootedCopyEdges H1.rooted (h1MapOf H1 H0 P φ c)) := by
    intro c1 _ c2 _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e1, he1m, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨e2, he2m, heq⟩
    induction e1 using Sym2.ind with
    | _ x1 y1 =>
      induction e2 using Sym2.ind with
      | _ x2 y2 =>
        have hclassify : ∀ (c : Fin P.numChild) (z : Fin 1 ⊕ Fin H1.v),
            (∃ w : Fin (P.numRoot + P.numChild), h1MapOf H1 H0 P φ c z = φ (.inl w) ∧
              (w = P.parent c ∨ w = P.childIdx c)) ∨
            (∃ u : H1NonSpec H1, h1MapOf H1 H0 P φ c z = φ (.inr (.inl (c, u)))) := by
          intro c z; cases z with
          | inl _ => exact Or.inl ⟨P.parent c, rfl, Or.inl rfl⟩
          | inr u =>
            by_cases hu : u = H1.special
            · subst hu; exact Or.inl ⟨P.childIdx c, h1MapOf_inr_spec H1 H0 P φ c, Or.inr rfl⟩
            · exact Or.inr ⟨⟨u, hu⟩, h1MapOf_inr_ne H1 H0 P φ c hu⟩
        have hnot_eq_par : ∀ (c : Fin P.numChild) (z : Fin 1 ⊕ Fin H1.v),
            h1MapOf H1 H0 P φ c z = φ (.inl (P.parent c)) → ∃ i : Fin 1, z = .inl i := by
          intro c z hz; cases z with
          | inl i => exact ⟨i, rfl⟩
          | inr u =>
            by_cases hu : u = H1.special
            · subst hu; rw [h1MapOf_inr_spec] at hz
              have hv := congrArg Fin.val (Sum.inl.inj (φ.injective hz))
              have := P.parent_lt c
              change P.numRoot + c.val = (P.parent c).val at hv; omega
            · rw [h1MapOf_inr_ne H1 H0 P φ c hu] at hz; cases φ.injective hz
        have hnot_eq_chi : ∀ (c : Fin P.numChild) (z : Fin 1 ⊕ Fin H1.v),
            h1MapOf H1 H0 P φ c z = φ (.inl (P.childIdx c)) → z = .inr H1.special := by
          intro c z hz; cases z with
          | inl _ =>
            rw [h1MapOf_inl] at hz
            have hv := congrArg Fin.val (Sum.inl.inj (φ.injective hz))
            have := P.parent_lt c
            change (P.parent c).val = P.numRoot + c.val at hv; omega
          | inr u =>
            by_cases hu : u = H1.special
            · rw [hu]
            · rw [h1MapOf_inr_ne H1 H0 P φ c hu] at hz; cases φ.injective hz
        have hno_match : ∀ (a1 b1 a2 b2 : Fin 1 ⊕ Fin H1.v),
            H1.rooted.graph.Adj a1 b1 → H1.rooted.graph.Adj a2 b2 →
            h1MapOf H1 H0 P φ c1 a1 = h1MapOf H1 H0 P φ c2 a2 →
            h1MapOf H1 H0 P φ c1 b1 = h1MapOf H1 H0 P φ c2 b2 → False := by
          intro a1 b1 a2 b2 hadj1 hadj2 ha hb
          have hns_hit : ∀ (ca cb : Fin P.numChild) (za zb : Fin 1 ⊕ Fin H1.v) (u : H1NonSpec H1),
              ca ≠ cb → h1MapOf H1 H0 P φ ca za = φ (.inr (.inl (ca, u))) →
              h1MapOf H1 H0 P φ ca za = h1MapOf H1 H0 P φ cb zb → False := by
            intro ca cb za zb u hcab hza heq'
            rw [hza] at heq'
            rcases hclassify cb zb with ⟨w, hw, _⟩ | ⟨u', hu'⟩
            · rw [hw] at heq'; cases φ.injective heq'
            · rw [hu'] at heq'
              exact hcab (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (φ.injective heq')))).1
          rcases hclassify c1 a1 with ⟨va1, hva1, hva1c⟩ | ⟨ua1, hua1⟩
          · rcases hclassify c1 b1 with ⟨vb1, hvb1, hvb1c⟩ | ⟨ub1, hub1⟩
            · rcases hclassify c2 a2 with ⟨va2, hva2, hva2c⟩ | ⟨ua2, hua2⟩
              · rcases hclassify c2 b2 with ⟨vb2, hvb2, hvb2c⟩ | ⟨ub2, hub2⟩
                · have eq_a : va1 = va2 := Sum.inl.inj (φ.injective (hva1.symm.trans (ha.trans hva2)))
                  have eq_b : vb1 = vb2 := Sum.inl.inj (φ.injective (hvb1.symm.trans (hb.trans hvb2)))
                  have hlt1 := P.parent_lt c1; have hlt2 := P.parent_lt c2
                  rcases hva1c with rfl | rfl <;> rcases hvb1c with rfl | rfl
                  · rcases hnot_eq_par c1 a1 hva1 with ⟨i, rfl⟩
                    rcases hnot_eq_par c1 b1 hvb1 with ⟨j, rfl⟩
                    exact H1.rooted.no_root_edge i j hadj1
                  · rcases hva2c with rfl | rfl <;> rcases hvb2c with rfl | rfl
                    · rcases hnot_eq_par c2 a2 hva2 with ⟨i, rfl⟩
                      rcases hnot_eq_par c2 b2 hvb2 with ⟨j, rfl⟩
                      exact H1.rooted.no_root_edge i j hadj2
                    · have hv := congrArg Fin.val eq_b
                      change P.numRoot + c1.val = P.numRoot + c2.val at hv
                      exact hne (Fin.ext (by omega))
                    · have h1v := congrArg Fin.val eq_a; have h2v := congrArg Fin.val eq_b
                      change (P.parent c1).val = P.numRoot + c2.val at h1v
                      change P.numRoot + c1.val = (P.parent c2).val at h2v
                      omega
                    · have hv := congrArg Fin.val eq_b
                      change P.numRoot + c1.val = P.numRoot + c2.val at hv
                      exact hne (Fin.ext (by omega))
                  · rcases hva2c with rfl | rfl <;> rcases hvb2c with rfl | rfl
                    · rcases hnot_eq_par c2 a2 hva2 with ⟨i, rfl⟩
                      rcases hnot_eq_par c2 b2 hvb2 with ⟨j, rfl⟩
                      exact H1.rooted.no_root_edge i j hadj2
                    · have h1v := congrArg Fin.val eq_a; have h2v := congrArg Fin.val eq_b
                      change P.numRoot + c1.val = (P.parent c2).val at h1v
                      change (P.parent c1).val = P.numRoot + c2.val at h2v
                      omega
                    · have hv := congrArg Fin.val eq_a
                      change P.numRoot + c1.val = P.numRoot + c2.val at hv
                      exact hne (Fin.ext (by omega))
                    · have hv := congrArg Fin.val eq_a
                      change P.numRoot + c1.val = P.numRoot + c2.val at hv
                      exact hne (Fin.ext (by omega))
                  · have ha1 := hnot_eq_chi c1 a1 hva1
                    have hb1 := hnot_eq_chi c1 b1 hvb1
                    rw [ha1, hb1] at hadj1
                    exact H1.rooted.graph.loopless.irrefl (.inr H1.special) hadj1
                · exact hns_hit c2 c1 b2 b1 ub2 hne.symm hub2 hb.symm
              · exact hns_hit c2 c1 a2 a1 ua2 hne.symm hua2 ha.symm
            · exact hns_hit c1 c2 b1 b2 ub1 hne hub1 hb
          · exact hns_hit c1 c2 a1 a2 ua1 hne hua1 ha
        have hadj1 : H1.rooted.graph.Adj x1 y1 := H1.rooted.graph.mem_edgeFinset.mp he1m
        have hadj2 : H1.rooted.graph.Adj x2 y2 := H1.rooted.graph.mem_edgeFinset.mp he2m
        simp only [Sym2.map_pair_eq, Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hno_match x1 y1 x2 y2 hadj1 hadj2 ha.symm hb.symm
        · exact hno_match x1 y1 y2 x2 hadj1 (H1.rooted.graph.symm.symm _ _ hadj2) hb.symm ha.symm
  have h0_has_int : ∀ (e : P.posH0) (x y : Fin 2 ⊕ Fin H0.v),
      H0.rooted.graph.Adj x y → (∃ w : Fin H0.v, x = .inr w ∨ y = .inr w) := by
    intro _ x y hadj
    cases x with
    | inl i => cases y with
      | inl j => exact (H0.rooted.no_root_edge i j hadj).elim
      | inr w => exact ⟨w, Or.inr rfl⟩
    | inr w => exact ⟨w, Or.inl rfl⟩
  have h0_disj : Set.PairwiseDisjoint (Finset.univ : Finset P.posH0)
      (fun e => rootedCopyEdges H0.rooted (h0MapOf H1 H0 P φ hdisj e)) := by
    intro e1 _ e2 _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro ed he1 he2
    rcases Finset.mem_image.mp he1 with ⟨ed1, hed1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨ed2, hed2, heq⟩
    induction ed1 using Sym2.ind with
    | _ x1 y1 =>
      obtain ⟨w1, hw1⟩ := h0_has_int e1 x1 y1 (H0.rooted.graph.mem_edgeFinset.mp hed1)
      have hmem : h0MapOf H1 H0 P φ hdisj e1 (.inr w1) ∈ Sym2.map (h0MapOf H1 H0 P φ hdisj e2) ed2 := by
        rw [heq]
        rcases hw1 with rfl | rfl <;> simp
      rcases Sym2.mem_map.mp hmem with ⟨z, _, hz⟩
      dsimp only [h0MapOf, Function.Embedding.coeFn_mk] at hz
      cases z with
      | inl i =>
        fin_cases i
        · cases φ.injective hz
        · cases he2v : e2.val.2 with
          | inl q => simp [he2v] at hz; cases φ.injective hz
          | inr u =>
            simp [he2v] at hz
            exact hdisj (.inr (.inr (e1, w1))) (hz.symm ▸ P.posH0_in_U e2.val e2.property u he2v)
      | inr w2 =>
        exact hne (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (φ.injective hz)))).1.symm
  have h10_disj : Disjoint
      (Finset.univ.biUnion fun c : Fin P.numChild => rootedCopyEdges H1.rooted (h1MapOf H1 H0 P φ c))
      (Finset.univ.biUnion fun e : P.posH0 => rootedCopyEdges H0.rooted (h0MapOf H1 H0 P φ hdisj e)) := by
    rw [Finset.disjoint_left]; intro ed h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨c, _, hc⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨e, _, he⟩
    rcases Finset.mem_image.mp hc with ⟨ed1, _, rfl⟩
    rcases Finset.mem_image.mp he with ⟨ed2, hed2, heq⟩
    induction ed2 using Sym2.ind with
    | _ x2 y2 =>
      obtain ⟨w2, hw2⟩ := h0_has_int e x2 y2 (H0.rooted.graph.mem_edgeFinset.mp hed2)
      have hmem : h0MapOf H1 H0 P φ hdisj e (.inr w2) ∈ Sym2.map (h1MapOf H1 H0 P φ c) ed1 := by
        rw [← heq]
        rcases hw2 with rfl | rfl <;> simp
      rcases Sym2.mem_map.mp hmem with ⟨z, _, hz⟩
      rcases h1_mem_range c z with ⟨x, hx⟩
      rw [hx] at hz
      have hval := φ.injective hz
      cases x with
      | inl _ => cases hval
      | inr _ => cases hval
  unfold omegaEdges
  rw [Finset.card_union_of_disjoint h10_disj, Finset.card_biUnion h1_disj, Finset.card_biUnion h0_disj]
  simp_rw [card_rootedCopyEdges]
  simp

/-- Sub-balance of any nonempty subset W ⊆ OmegaV (even allowing edges into P.U):
|W| - (a/b) * e(W ∪ U) ≥ 1/b. -/
private lemma treePattern_sub_balance {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (ha : 1 ≤ a) (hab : a < b) (P : TreePattern a n)
    (φ : OmegaV H1 H0 P ↪ Fin n) (hdisj : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U)
    (W : Finset (OmegaV H1 H0 P)) (hW : W.Nonempty) :
    let E_W := (omegaEdges H1 H0 P φ hdisj).filter (fun e => ∀ w ∈ e, w ∈ W.image φ ∨ w ∈ P.U)
    (W.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (E_W.card : ℝ) ≥ 1 / (b : ℝ) := by
  classical
  intro E_W
  have hb : 1 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hba_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos (by exact_mod_cast ha) hb_pos
  have hbal1 : (H1.v : ℝ) - ((a : ℝ) / (b : ℝ)) * (H1.rooted.edgeCount : ℝ) = 0 := by
    have h : (b : ℝ) * (H1.v : ℝ) = (a : ℝ) * (H1.rooted.edgeCount : ℝ) := by exact_mod_cast H1.balanced_eq
    field_simp [hb_pos.ne']; linarith
  have hbal0 : (H0.v : ℝ) - ((a : ℝ) / (b : ℝ)) * (H0.rooted.edgeCount : ℝ) = 0 := by
    have h : (b : ℝ) * (H0.v : ℝ) = (a : ℝ) * (H0.rooted.edgeCount : ℝ) := by exact_mod_cast H0.balanced_eq
    field_simp [hb_pos.ne']; linarith
  -- Decompose W into: skeleton vertices S, H1 non-special interiors, H0 interiors
  let S : Finset (Fin (P.numRoot + P.numChild)) := Finset.univ.filter (fun x => Sum.inl x ∈ W)
  let T1 : Fin P.numChild → Finset (Fin H1.v) := fun c =>
    Finset.univ.filter (fun u =>
      if h : u = H1.special then Sum.inl (P.childIdx c) ∈ W
      else Sum.inr (Sum.inl (c, ⟨u, h⟩)) ∈ W)
  let T0 : P.posH0 → Finset (Fin H0.v) := fun e =>
    Finset.univ.filter (fun w => Sum.inr (Sum.inr (e, w)) ∈ W)
  -- Vertex count decomposition: |W| = |S ∩ roots| + ∑_c |T1 c| + ∑_e |T0 e|
  let Rset : Finset (Fin (P.numRoot + P.numChild)) :=
    S.filter (fun x => x.val < P.numRoot)
  have hW_card : W.card = Rset.card + ∑ c : Fin P.numChild, (T1 c).card + ∑ e : P.posH0, (T0 e).card := by
    let WR := Rset.image (Sum.inl : Fin (P.numRoot + P.numChild) → OmegaV H1 H0 P)
    let W1 : Fin P.numChild → Finset (OmegaV H1 H0 P) := fun c =>
      (T1 c).image (fun u => if h : u = H1.special then .inl (P.childIdx c) else .inr (.inl (c, ⟨u, h⟩)))
    let W0 : P.posH0 → Finset (OmegaV H1 H0 P) := fun e =>
      (T0 e).image (fun w => .inr (.inr (e, w)))
    have hpart : W = WR ∪ Finset.univ.biUnion W1 ∪ Finset.univ.biUnion W0 := by
      ext z; cases z with
      | inl x =>
        by_cases hx : x.val < P.numRoot
        · constructor
          · intro hw
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hx⟩, rfl⟩))
          · intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h0
            · rcases Finset.mem_union.mp h1 with hR | h1'
              · rcases Finset.mem_image.mp hR with ⟨x', hx', heq⟩
                have := Sum.inl.inj heq; subst this
                exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).2
              · rcases Finset.mem_biUnion.mp h1' with ⟨c, _, hc⟩
                rcases Finset.mem_image.mp hc with ⟨u, _, heq⟩
                by_cases hs : u = H1.special
                · rw [dif_pos hs] at heq
                  have hv := congrArg Fin.val (Sum.inl.inj heq)
                  change P.numRoot + c.val = x.val at hv; omega
                · rw [dif_neg hs] at heq; cases heq
            · rcases Finset.mem_biUnion.mp h0 with ⟨e, _, he⟩
              rcases Finset.mem_image.mp he with ⟨w, _, heq⟩; cases heq
        · have hx_lt : x.val < P.numRoot + P.numChild := x.isLt
          let c : Fin P.numChild := ⟨x.val - P.numRoot, by omega⟩
          have hceq : P.childIdx c = x := Fin.ext (by change P.numRoot + (x.val - P.numRoot) = x.val; omega)
          constructor
          · intro hW'
            apply Finset.mem_union_left
            apply Finset.mem_union_right
            refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨H1.special, ?_, ?_⟩⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hceq, hW']⟩
            · simp [hceq]
          · intro hmem
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, WR, Rset, S,
              W1, W0, Finset.mem_image, Finset.mem_filter] at hmem
            rcases hmem with (⟨x', ⟨hxW, hxlt⟩, hx'⟩ | ⟨c', u', hu', hu'eq⟩) | ⟨_, _, _, heq⟩
            · cases Sum.inl.inj hx'; omega
            · by_cases hs : u' = H1.special
              · rw [dif_pos hs] at hu'eq
                simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and, hs, dite_true] at hu'
                have := Sum.inl.inj hu'eq; rwa [← this]
              · rw [dif_neg hs] at hu'eq; cases hu'eq
            · cases heq
      | inr z' =>
        cases z' with
        | inl p =>
          rcases p with ⟨c, ⟨u, hu⟩⟩
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, WR, Rset, S,
            W1, W0, Finset.mem_image, Finset.mem_filter]
          constructor
          · intro hw
            left; right
            exact ⟨c, u, by simp [T1, hu, hw], by simp [hu]⟩
          · rintro ((⟨_, _, h⟩ | ⟨c', u', hu', h⟩) | ⟨_, _, _, h⟩)
            · cases h
            · by_cases hs : u' = H1.special
              · rw [dif_pos hs] at h; cases h
              · rw [dif_neg hs] at h
                simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and, hs, dite_false] at hu'
                have hpair := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
                have hc : c' = c := hpair.1
                subst hc
                have hu_eq : u' = u := congrArg Subtype.val hpair.2
                subst hu_eq
                exact hu'
            · cases h
        | inr p =>
          rcases p with ⟨e, w⟩
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, WR, Rset, S,
            W1, W0, Finset.mem_image, Finset.mem_filter]
          constructor
          · intro hw; right; exact ⟨e, w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
          · rintro ((⟨_, _, h⟩ | ⟨_, u', _, h⟩) | ⟨e', w', hw', h⟩)
            · cases h
            · by_cases hs : u' = H1.special <;> simp [hs] at h
            · have hpair := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))
              have he : e' = e := hpair.1; subst he
              have hw : w' = w := hpair.2; subst hw
              exact (Finset.mem_filter.mp hw').2
    have hcard_W1 : ∀ c, (W1 c).card = (T1 c).card := fun c =>
      Finset.card_image_of_injective _ fun u1 u2 h => by
        by_cases h1 : u1 = H1.special <;> by_cases h2 : u2 = H1.special
        · rw [h1, h2]
        · rw [dif_pos h1, dif_neg h2] at h; cases h
        · rw [dif_neg h1, dif_pos h2] at h; cases h
        · rw [dif_neg h1, dif_neg h2] at h
          exact congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
    have hcard_W0 : ∀ e, (W0 e).card = (T0 e).card := fun e =>
      Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
    have hd1 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.numChild)) W1 := by
      intro c1 _ c2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨u2, _, heq⟩
      by_cases h1 : u1 = H1.special <;> by_cases h2 : u2 = H1.special
      · rw [dif_pos h1, dif_pos h2] at heq
        have hv := congrArg Fin.val (Sum.inl.inj heq)
        change P.numRoot + c2.val = P.numRoot + c1.val at hv
        exact hne (Fin.ext (by omega))
      · rw [dif_pos h1, dif_neg h2] at heq; cases heq
      · rw [dif_neg h1, dif_pos h2] at heq; cases heq
      · rw [dif_neg h1, dif_neg h2] at heq
        exact hne (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj heq))).1.symm
    have hd0 : Set.PairwiseDisjoint (Finset.univ : Finset P.posH0) W0 := by
      intro e1 _ e2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨w1, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨w2, _, heq⟩
      exact hne (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj heq))).1.symm
    have hd_R1 : Disjoint WR (Finset.univ.biUnion W1) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_biUnion.mp hz2 with ⟨c, _, hc⟩
      rcases Finset.mem_image.mp hc with ⟨u, _, heq⟩
      have hxlt := (Finset.mem_filter.mp hx).2
      by_cases hu : u = H1.special
      · rw [dif_pos hu] at heq
        have hv := congrArg Fin.val (Sum.inl.inj heq)
        change P.numRoot + c.val = x.val at hv; omega
      · rw [dif_neg hu] at heq; cases heq
    have hd_R1_0 : Disjoint (WR ∪ Finset.univ.biUnion W1) (Finset.univ.biUnion W0) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_biUnion.mp hz2 with ⟨e, _, he⟩
      rcases Finset.mem_image.mp he with ⟨w, _, rfl⟩
      rcases Finset.mem_union.mp hz1 with hR | h1
      · rcases Finset.mem_image.mp hR with ⟨x, _, heq⟩; cases heq
      · rcases Finset.mem_biUnion.mp h1 with ⟨c, _, hc⟩
        rcases Finset.mem_image.mp hc with ⟨u, _, heq⟩
        by_cases hu : u = H1.special <;> simp [hu] at heq
    rw [hpart, Finset.card_union_of_disjoint hd_R1_0, Finset.card_union_of_disjoint hd_R1,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_biUnion hd1, Finset.card_biUnion hd0]
    simp_rw [hcard_W1, hcard_W0]
  -- Edge count upper bound: e(W) ≤ ∑_c subEdgeCount(T1 c) + ∑_e subEdgeCount(T0 e)
  -- (and if T1 c = univ while parent c ∉ S, subEdgeCount drops by ≥ 1; similarly for T0 e)
  let c1Cost : Fin P.numChild → ℝ := fun c =>
    if T1 c = Finset.univ ∧ P.parent c ∉ S then
      (H1.v : ℝ) - ((a : ℝ) / (b : ℝ)) * ((H1.rooted.edgeCount - 1 : ℕ) : ℝ)
    else ((T1 c).card : ℝ) - ((a : ℝ) / (b : ℝ)) * (H1.rooted.subEdgeCount (T1 c) : ℝ)
  let c0Cost : P.posH0 → ℝ := fun e =>
    if T0 e = Finset.univ ∧ (e.val.1 ∉ S ∨ match e.val.2 with | .inl q => q ∉ S | .inr _ => False) then
      (H0.v : ℝ) - ((a : ℝ) / (b : ℝ)) * ((H0.rooted.edgeCount - 1 : ℕ) : ℝ)
    else ((T0 e).card : ℝ) - ((a : ℝ) / (b : ℝ)) * (H0.rooted.subEdgeCount (T0 e) : ℝ)
  have hc1_nonneg : ∀ c, 0 ≤ c1Cost c := by
    intro c; dsimp only [c1Cost]
    split_ifs with hfull
    · have hpos : 1 ≤ H1.rooted.edgeCount := by
        have hbal_e := H1.balanced_eq
        have : 0 < a * H1.rooted.edgeCount := by rw [← hbal_e]; exact Nat.mul_pos (by omega) H1.hv_pos
        exact Nat.pos_of_mul_pos_left this
      rw [Nat.cast_sub hpos]; push_cast; linarith
    · by_cases he : T1 c = ∅
      · rw [he, H1.rooted.subEdgeCount_empty]; simp
      · by_cases hu : T1 c = Finset.univ
        · rw [hu, H1.rooted.subEdgeCount_univ, Finset.card_univ, Fintype.card_fin, hbal1]
        · have hsb := H1.strict_balance (T1 c) (Finset.nonempty_iff_ne_empty.mpr he) hu
          have hbinv : 0 < 1 / (b : ℝ) := div_pos zero_lt_one hb_pos
          linarith
  have hc0_nonneg : ∀ e, 0 ≤ c0Cost e := by
    intro e; dsimp only [c0Cost]
    split_ifs with hfull
    · have hpos : 1 ≤ H0.rooted.edgeCount := by
        have hbal_e := H0.balanced_eq
        have : 0 < a * H0.rooted.edgeCount := by rw [← hbal_e]; exact Nat.mul_pos (by omega) H0.hv_pos
        exact Nat.pos_of_mul_pos_left this
      rw [Nat.cast_sub hpos]; push_cast; linarith
    · by_cases he : T0 e = ∅
      · rw [he, H0.rooted.subEdgeCount_empty]; simp
      · by_cases hu : T0 e = Finset.univ
        · rw [hu, H0.rooted.subEdgeCount_univ, Finset.card_univ, Fintype.card_fin, hbal0]
        · have hsb := H0.strict_balance (T0 e) (Finset.nonempty_iff_ne_empty.mpr he) hu
          have hbinv : 0 < 1 / (b : ℝ) := div_pos zero_lt_one hb_pos
          linarith
  have hsum_le : (Rset.card : ℝ) + ∑ c : Fin P.numChild, c1Cost c + ∑ e : P.posH0, c0Cost e ≤
      (W.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (E_W.card : ℝ) := by
    have hE_le : E_W.card ≤
        (∑ c : Fin P.numChild,
          if T1 c = Finset.univ ∧ P.parent c ∉ S then H1.rooted.edgeCount - 1
          else H1.rooted.subEdgeCount (T1 c)) +
        (∑ e : P.posH0,
          if T0 e = Finset.univ ∧ (e.val.1 ∉ S ∨ match e.val.2 with | .inl q => q ∉ S | .inr _ => False)
          then H0.rooted.edgeCount - 1 else H0.rooted.subEdgeCount (T0 e)) := by
      have hsub : E_W ⊆
          (Finset.univ.biUnion fun c : Fin P.numChild =>
            (rootedCopyEdges H1.rooted (h1MapOf H1 H0 P φ c)).filter (fun ed => ∀ w ∈ ed, w ∈ W.image φ ∨ w ∈ P.U)) ∪
          (Finset.univ.biUnion fun e : P.posH0 =>
            (rootedCopyEdges H0.rooted (h0MapOf H1 H0 P φ hdisj e)).filter (fun ed => ∀ w ∈ ed, w ∈ W.image φ ∨ w ∈ P.U)) := by
        intro ed hed
        have hed1 := (Finset.mem_filter.mp hed).1
        have hed2 := (Finset.mem_filter.mp hed).2
        rcases Finset.mem_union.mp hed1 with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨c, hc, hce⟩
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hce, hed2⟩⟩)
        · rcases Finset.mem_biUnion.mp h2 with ⟨e, he, hee⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hee, hed2⟩⟩)
      refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
      refine Nat.add_le_add (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun c _ => ?_))
        (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun e _ => ?_))
      · -- H1-copy edge bound
        let f := h1MapOf H1 H0 P φ c
        have hVsub : (rootedCopyEdges H1.rooted f).filter (fun ed => ∀ w ∈ ed, w ∈ W.image φ ∨ w ∈ P.U) ⊆
            (rootedCopyEdges H1.rooted f).filter (fun ed => ∀ w ∈ ed, w ∈
              (Finset.univ.image fun i : Fin 1 => f (.inl i)) ∪ ((T1 c).image fun u => f (.inr u))) := by
          intro ed hed
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hed).1, fun w hw => ?_⟩
          have hwW0 := (Finset.mem_filter.mp hed).2 w hw
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hed).1 with ⟨e0, _, rfl⟩
          rcases Sym2.mem_map.mp hw with ⟨x, _, rfl⟩
          cases x with
          | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          | inr u =>
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, ?_, rfl⟩)
            have hwW : f (.inr u) ∈ W.image φ := hwW0.resolve_right fun hU => by
              by_cases hu : u = H1.special
              · subst hu; exact hdisj _ ((h1MapOf_inr_spec H1 H0 P φ c) ▸ hU)
              · exact hdisj _ ((h1MapOf_inr_ne H1 H0 P φ c hu) ▸ hU)
            rcases Finset.mem_image.mp hwW with ⟨z, hzW, hz_eq⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_cases hu : u = H1.special
            · subst hu
              rw [dif_pos rfl]
              rw [show f (.inr H1.special) = φ (.inl (P.childIdx c)) from h1MapOf_inr_spec H1 H0 P φ c] at hz_eq
              rwa [← φ.injective hz_eq]
            · rw [dif_neg hu]
              rw [show f (.inr u) = φ (.inr (.inl (c, ⟨u, hu⟩))) from h1MapOf_inr_ne H1 H0 P φ c hu] at hz_eq
              rwa [← φ.injective hz_eq]
        split_ifs with hfull
        · let eroot : Sym2 (Fin n) := s(f (.inl 0), f (.inr H1.special))
          have heroot_mem : eroot ∈ rootedCopyEdges H1.rooted f :=
            Finset.mem_image.mpr ⟨s(.inl 0, .inr H1.special),
              H1.rooted.graph.mem_edgeFinset.mpr H1.root_adj_special, rfl⟩
          have heroot_not : eroot ∉ (rootedCopyEdges H1.rooted f).filter (fun ed => ∀ w ∈ ed, w ∈ W.image φ ∨ w ∈ P.U) := by
            intro hm
            have hparW0 := (Finset.mem_filter.mp hm).2 (f (.inl 0)) (by simp [eroot])
            have hparW : f (.inl 0) ∈ W.image φ := hparW0.resolve_right fun hU =>
              hdisj _ ((h1MapOf_inl H1 H0 P φ c 0) ▸ hU)
            rcases Finset.mem_image.mp hparW with ⟨z, hzW, hz_eq⟩
            have hz_val := φ.injective hz_eq
            exact hfull.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_val ▸ hzW⟩)
          have hsub_er : (rootedCopyEdges H1.rooted f).filter (fun ed => ∀ w ∈ ed, w ∈ W.image φ ∨ w ∈ P.U) ⊆
              (rootedCopyEdges H1.rooted f).erase eroot := by
            intro ed hed; exact Finset.mem_erase.mpr ⟨fun h => heroot_not (h ▸ hed), (Finset.mem_filter.mp hed).1⟩
          calc _ ≤ ((rootedCopyEdges H1.rooted f).erase eroot).card := Finset.card_le_card hsub_er
            _ = (rootedCopyEdges H1.rooted f).card - 1 := Finset.card_erase_of_mem heroot_mem
            _ = H1.rooted.edgeCount - 1 := by rw [card_rootedCopyEdges]
        · rw [← card_rootedCopyEdges_in_sub H1.rooted f (T1 c)]
          exact Finset.card_le_card hVsub
      · -- H0-copy edge bound
        let f := h0MapOf H1 H0 P φ hdisj e
        have hVsub : (rootedCopyEdges H0.rooted f).filter (fun ed => ∀ w ∈ ed, w ∈ W.image φ ∨ w ∈ P.U) ⊆
            (rootedCopyEdges H0.rooted f).filter (fun ed => ∀ w ∈ ed, w ∈
              (Finset.univ.image fun i : Fin 2 => f (.inl i)) ∪ ((T0 e).image fun w => f (.inr w))) := by
          intro ed hed
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hed).1, fun w hw => ?_⟩
          have hwW0 := (Finset.mem_filter.mp hed).2 w hw
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hed).1 with ⟨e0, _, rfl⟩
          rcases Sym2.mem_map.mp hw with ⟨x, _, rfl⟩
          cases x with
          | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          | inr u =>
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, ?_, rfl⟩)
            have hwW : f (.inr u) ∈ W.image φ := hwW0.resolve_right fun hU =>
              hdisj _ ((h0MapOf_inr H1 H0 P φ hdisj e u) ▸ hU)
            rcases Finset.mem_image.mp hwW with ⟨z, hzW, hz_eq⟩
            have hz_val := φ.injective hz_eq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_val ▸ hzW⟩
        split_ifs with hfull
        · rcases hfull.2 with hp1 | hp2
          · let eroot : Sym2 (Fin n) := s(f (.inl 0), f (.inr H0.r1_nbr))
            have heroot_mem : eroot ∈ rootedCopyEdges H0.rooted f :=
              Finset.mem_image.mpr ⟨s(.inl 0, .inr H0.r1_nbr),
                H0.rooted.graph.mem_edgeFinset.mpr H0.r1_adj, rfl⟩
            have heroot_not : eroot ∉ (rootedCopyEdges H0.rooted f).filter (fun ed => ∀ w ∈ ed, w ∈ W.image φ ∨ w ∈ P.U) := by
              intro hm
              have hW0 := (Finset.mem_filter.mp hm).2 (f (.inl 0)) (by simp [eroot])
              have hW' : f (.inl 0) ∈ W.image φ := hW0.resolve_right fun hU =>
                hdisj _ ((h0MapOf_inl0 H1 H0 P φ hdisj e) ▸ hU)
              rcases Finset.mem_image.mp hW' with ⟨z, hzW, hz_eq⟩
              exact hp1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.injective hz_eq ▸ hzW⟩)
            calc _ ≤ ((rootedCopyEdges H0.rooted f).erase eroot).card :=
                  Finset.card_le_card fun ed hed => Finset.mem_erase.mpr ⟨fun h => heroot_not (h ▸ hed), (Finset.mem_filter.mp hed).1⟩
              _ = (rootedCopyEdges H0.rooted f).card - 1 := Finset.card_erase_of_mem heroot_mem
              _ = H0.rooted.edgeCount - 1 := by rw [card_rootedCopyEdges]
          · let eroot : Sym2 (Fin n) := s(f (.inl 1), f (.inr H0.r2_nbr))
            have heroot_mem : eroot ∈ rootedCopyEdges H0.rooted f :=
              Finset.mem_image.mpr ⟨s(.inl 1, .inr H0.r2_nbr),
                H0.rooted.graph.mem_edgeFinset.mpr H0.r2_adj, rfl⟩
            have heroot_not : eroot ∉ (rootedCopyEdges H0.rooted f).filter (fun ed => ∀ w ∈ ed, w ∈ W.image φ ∨ w ∈ P.U) := by
              intro hm
              have hW0 := (Finset.mem_filter.mp hm).2 (f (.inl 1)) (by simp [eroot])
              cases he2 : e.val.2 with
              | inl q =>
                have hfq : f (.inl 1) = φ (.inl q) := by
                  change (match e.val.2 with | .inl q => φ (.inl q) | .inr u => u) = φ (.inl q)
                  rw [he2]
                have hW' : f (.inl 1) ∈ W.image φ := hW0.resolve_right fun hU => hdisj _ (hfq ▸ hU)
                rcases Finset.mem_image.mp hW' with ⟨z, hzW, hz_eq⟩
                rw [hfq] at hz_eq
                simp only [he2] at hp2
                exact hp2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.injective hz_eq ▸ hzW⟩)
              | inr u =>
                simp only [he2] at hp2
            calc _ ≤ ((rootedCopyEdges H0.rooted f).erase eroot).card :=
                  Finset.card_le_card fun ed hed => Finset.mem_erase.mpr ⟨fun h => heroot_not (h ▸ hed), (Finset.mem_filter.mp hed).1⟩
              _ = (rootedCopyEdges H0.rooted f).card - 1 := Finset.card_erase_of_mem heroot_mem
              _ = H0.rooted.edgeCount - 1 := by rw [card_rootedCopyEdges]
        · rw [← card_rootedCopyEdges_in_sub H0.rooted f (T0 e)]
          exact Finset.card_le_card hVsub
    have hE_r : (E_W.card : ℝ) ≤
        (∑ c : Fin P.numChild,
          ((if T1 c = Finset.univ ∧ P.parent c ∉ S then H1.rooted.edgeCount - 1
            else H1.rooted.subEdgeCount (T1 c) : ℕ) : ℝ)) +
        (∑ e : P.posH0,
          ((if T0 e = Finset.univ ∧ (e.val.1 ∉ S ∨ match e.val.2 with | .inl q => q ∉ S | .inr _ => False)
            then H0.rooted.edgeCount - 1 else H0.rooted.subEdgeCount (T0 e) : ℕ) : ℝ)) := by
      exact_mod_cast hE_le
    have hW_r : (W.card : ℝ) = (Rset.card : ℝ) + ∑ c : Fin P.numChild, ((T1 c).card : ℝ) +
        ∑ e : P.posH0, ((T0 e).card : ℝ) := by exact_mod_cast hW_card
    have hc1_eq : ∀ c, c1Cost c = ((T1 c).card : ℝ) -
        ((a : ℝ) / (b : ℝ)) * ((if T1 c = Finset.univ ∧ P.parent c ∉ S then H1.rooted.edgeCount - 1
          else H1.rooted.subEdgeCount (T1 c) : ℕ) : ℝ) := by
      intro c; dsimp only [c1Cost]
      split_ifs with hfull
      · rw [hfull.1, Finset.card_univ, Fintype.card_fin]
      · rfl
    have hc0_eq : ∀ e, c0Cost e = ((T0 e).card : ℝ) -
        ((a : ℝ) / (b : ℝ)) * ((if T0 e = Finset.univ ∧ (e.val.1 ∉ S ∨ match e.val.2 with | .inl q => q ∉ S | .inr _ => False)
          then H0.rooted.edgeCount - 1 else H0.rooted.subEdgeCount (T0 e) : ℕ) : ℝ) := by
      intro e; dsimp only [c0Cost]
      split_ifs with hfull
      · rw [hfull.1, Finset.card_univ, Fintype.card_fin]
      · rfl
    simp_rw [hc1_eq, hc0_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmul_le := mul_le_mul_of_nonneg_left hE_r hba_pos.le
    linarith
  -- At least one term is ≥ 1 / b
  have hge_one : 1 / (b : ℝ) ≤ (Rset.card : ℝ) + ∑ c : Fin P.numChild, c1Cost c + ∑ e : P.posH0, c0Cost e := by
    by_cases hR : Rset.Nonempty
    · have h1 : (1 : ℝ) ≤ (Rset.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hR
      have h2 : 1 / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (by exact_mod_cast hb)
      have hs1 : 0 ≤ ∑ c : Fin P.numChild, c1Cost c := Finset.sum_nonneg fun c _ => hc1_nonneg c
      have hs0 : 0 ≤ ∑ e : P.posH0, c0Cost e := Finset.sum_nonneg fun e _ => hc0_nonneg e
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      by_cases h1 : ∃ c : Fin P.numChild, (T1 c).Nonempty
      · -- Some T1 c is nonempty; take minimum cmin so parent cmin ∉ S
        let Cne := Finset.univ.filter (fun c : Fin P.numChild => (T1 c).Nonempty)
        have hCne : Cne.Nonempty := let ⟨c, hc⟩ := h1; ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
        let cmin := Cne.min' hCne
        have hcmin_ne : (T1 cmin).Nonempty := (Finset.mem_filter.mp (Finset.min'_mem Cne hCne)).2
        have hpar_not : P.parent cmin ∉ S := by
          intro hparS
          have hparW : Sum.inl (P.parent cmin) ∈ W := (Finset.mem_filter.mp hparS).2
          have hge_r : P.numRoot ≤ (P.parent cmin).val := by
            by_contra hlt; push Not at hlt
            have : P.parent cmin ∈ Rset := Finset.mem_filter.mpr ⟨hparS, hlt⟩
            rw [hR] at this; exact Finset.notMem_empty _ this
          let c' : Fin P.numChild := ⟨(P.parent cmin).val - P.numRoot, by have := P.parent_lt cmin; omega⟩
          have hc'_lt : c' < cmin := by
            change (P.parent cmin).val - P.numRoot < cmin.val
            have := P.parent_lt cmin; omega
          have hceq : P.childIdx c' = P.parent cmin :=
            Fin.ext (by change P.numRoot + ((P.parent cmin).val - P.numRoot) = (P.parent cmin).val; omega)
          have hc'_ne : c' ∈ Cne := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨H1.special, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hceq, hparW]⟩⟩⟩
          exact not_le_of_gt hc'_lt (Finset.min'_le Cne c' hc'_ne)
        have hc_ge : 1 / (b : ℝ) ≤ c1Cost cmin := by
          dsimp only [c1Cost]
          by_cases hu : T1 cmin = Finset.univ
          · rw [if_pos ⟨hu, hpar_not⟩]
            have hpos : 1 ≤ H1.rooted.edgeCount := by
              have := H1.balanced_eq
              have : 0 < a * H1.rooted.edgeCount := by rw [← this]; exact Nat.mul_pos (by omega) H1.hv_pos
              exact Nat.pos_of_mul_pos_left this
            rw [Nat.cast_sub hpos]; push_cast
            have : (1 : ℝ) / (b : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast ha) hb_pos.le
            linarith
          · rw [if_neg (fun h => hu h.1)]
            exact H1.strict_balance (T1 cmin) hcmin_ne hu
        have hle_s1 : c1Cost cmin ≤ ∑ c : Fin P.numChild, c1Cost c :=
          Finset.single_le_sum (fun c _ => hc1_nonneg c) (Finset.mem_univ cmin)
        have hs0 : 0 ≤ ∑ e : P.posH0, c0Cost e := Finset.sum_nonneg fun e _ => hc0_nonneg e
        have hRr : 0 ≤ (Rset.card : ℝ) := Nat.cast_nonneg _
        linarith
      · -- Rset = ∅ and all T1 c = ∅, so S = ∅, hence some T0 e0 is nonempty with e0.val.1 ∉ S
        push Not at h1
        have hS_empty : S = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hxS
          have hxW : Sum.inl x ∈ W := (Finset.mem_filter.mp hxS).2
          by_cases hlt : x.val < P.numRoot
          · have : x ∈ Rset := Finset.mem_filter.mpr ⟨hxS, hlt⟩
            rw [hR] at this; exact Finset.notMem_empty _ this
          · let c : Fin P.numChild := ⟨x.val - P.numRoot, by omega⟩
            have hceq : P.childIdx c = x := Fin.ext (by change P.numRoot + (x.val - P.numRoot) = x.val; omega)
            have hm : H1.special ∈ T1 c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hceq, hxW]⟩
            rw [h1 c] at hm; exact Finset.notMem_empty _ hm
        have h0_ex : ∃ e : P.posH0, (T0 e).Nonempty := by
          rcases hW with ⟨z, hz⟩
          cases z with
          | inl x =>
            have : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
            rw [hS_empty] at this; exact (Finset.notMem_empty _ this).elim
          | inr z' =>
            cases z' with
            | inl p =>
              have hm : p.2.val ∈ T1 p.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p.2.property, hz]⟩
              rw [h1 p.1] at hm; exact (Finset.notMem_empty _ hm).elim
            | inr p =>
              exact ⟨p.1, p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
        rcases h0_ex with ⟨e0, he0⟩
        have hc_ge : 1 / (b : ℝ) ≤ c0Cost e0 := by
          dsimp only [c0Cost]
          by_cases hu : T0 e0 = Finset.univ
          · rw [if_pos ⟨hu, Or.inl (by rw [hS_empty]; exact Finset.notMem_empty _)⟩]
            have hpos : 1 ≤ H0.rooted.edgeCount := by
              have := H0.balanced_eq
              have : 0 < a * H0.rooted.edgeCount := by rw [← this]; exact Nat.mul_pos (by omega) H0.hv_pos
              exact Nat.pos_of_mul_pos_left this
            rw [Nat.cast_sub hpos]; push_cast
            have : (1 : ℝ) / (b : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast ha) hb_pos.le
            linarith
          · rw [if_neg (fun h => hu h.1)]
            exact H0.strict_balance (T0 e0) he0 hu
        have hle_s0 : c0Cost e0 ≤ ∑ e : P.posH0, c0Cost e :=
          Finset.single_le_sum (fun e _ => hc0_nonneg e) (Finset.mem_univ e0)
        have hs1 : 0 ≤ ∑ c : Fin P.numChild, c1Cost c := Finset.sum_nonneg fun c _ => hc1_nonneg c
        have hRr : 0 ≤ (Rset.card : ℝ) := Nat.cast_nonneg _
        linarith
  exact le_trans hge_one hsum_le

/-
### Module 3D (cont.): Deterministic Isolation Lemmas (iso_H1 and iso_H0)
-/

/-- If G has a single cut-vertex vcut separating S from Sᶜ, then any embedding of a 2-connected
graph H (with |V| ≥ 3) into G lies inside S ∪ {vcut} or inside Sᶜ ∪ {vcut}. -/

private def GraphIso {a b : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) : Prop :=
  ∀ (n r c : ℕ) (p : Fin c → Fin (r + c)) (U : Finset (Fin n))
    (P : Finset (Fin (r + c) × (Fin (r + c) ⊕ Fin n))) (E C : Finset (Sym2 (Fin n)))
    (φ : (Fin (r + c) ⊕ (Fin c × {u // u ≠ H1.special}) ⊕ (P × Fin H0.v)) ↪ Fin n),
    1 ≤ r → (∀ i, (p i).val < r + i.val) →
    (∀ e ∈ P, e.2 ≠ .inl e.1 ∧ (∀ u, e.2 = .inr u → u ∈ U) ∧
      ∀ q, e.2 = .inl q → ∀ w : (SimpleGraph.fromRel fun x y => ∃ i, x = p i ∧ y = Fin.natAdd r i).Walk e.1 q, 3 * a + 10 < w.length) →
    (∀ e ∈ E, ∀ w ∈ e, w ∈ U) → (∀ z, φ z ∉ U) → (∀ e ∈ C, ∀ w ∈ e, w ∉ Set.range φ) →
    let M := E ∪
      (Finset.univ.biUnion fun i => H1.rooted.graph.edgeFinset.image (Sym2.map fun z => z.elim (fun _ => φ (.inl (p i))) fun u => if h : u = H1.special then φ (.inl (Fin.natAdd r i)) else φ (.inr (.inl (i, ⟨u, h⟩))))) ∪
      (Finset.univ.biUnion fun e : P => H0.rooted.graph.edgeFinset.image (Sym2.map fun z => z.elim (fun j => if j = 0 then φ (.inl e.1.1) else e.1.2.elim (φ ∘ .inl) id) fun u => φ (.inr (.inr (e, u)))))
    let G := SimpleGraph.fromEdgeSet ((M ∪ C : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
    (∀ x (f : Fin 1 ⊕ Fin H1.v ↪ Fin n), (∀ u w, H1.rooted.graph.Adj u w → G.Adj (f u) (f w)) → f (.inl 0) = φ (.inl x) →
      ∃ i, p i = x ∧ f (.inr H1.special) = φ (.inl (Fin.natAdd r i))) ∧
    ∀ x t (f : Fin 2 ⊕ Fin H0.v ↪ Fin n), t ≠ .inl x → (∀ u, t = .inr u → u ∈ U) → (x, t) ∉ P →
      (∀ q, t = .inl q → (q, .inl x) ∉ P) → (∀ u w, H0.rooted.graph.Adj u w → G.Adj (f u) (f w)) →
      s(f (.inl 0), f (.inl 1)) ≠ s(φ (.inl x), t.elim (φ ∘ .inl) id)

private lemma forb_copy_hits_block_edge {a b n : ℕ}
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (hIso : GraphIso H1 H0) (P : TreePattern a n)
    (E_U : Finset (Sym2 (Fin n))) (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (φ : OmegaV H1 H0 P ↪ Fin n)
    (hdisjU : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U)
    (S' : Finset (Sym2 (Fin n)))
    (F : Finset (Sym2 (Fin n)))
    (hF_sub : F ⊆ (E_U ∪ omegaEdges H1 H0 P φ hdisjU) ∪ S')
    (hF_forb :
      (∃ x ∈ P.forbH1, ∃ f : Fin 1 ⊕ Fin H1.v ↪ Fin n,
        F = rootedCopyEdges H1.rooted f ∧ f (.inl 0) = φ (.inl x) ∧
        ∀ c : Fin P.numChild, P.parent c = x → f (.inr H1.special) ≠ φ (.inl (P.childIdx c))) ∨
      (∃ e0 ∈ P.forbH0, ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
        F = rootedCopyEdges H0.rooted f ∧
        ((f (.inl 0) = φ (.inl e0.1) ∧ f (.inl 1) = (match e0.2 with | .inl q => φ (.inl q) | .inr u => u)) ∨
         (f (.inl 1) = φ (.inl e0.1) ∧ f (.inl 0) = (match e0.2 with | .inl q => φ (.inl q) | .inr u => u))))) :
    ∃ ed ∈ F, ed ∈ S' \ (E_U ∪ omegaEdges H1 H0 P φ hdisjU) ∧
      ∃ w ∈ ed, w ∈ Set.range φ := by
  classical
  let M := E_U ∪ omegaEdges H1 H0 P φ hdisjU
  by_contra hno
  push Not at hno
  let C := F ∩ (S' \ M)
  have hC_disj : ∀ ed ∈ C, ∀ w ∈ ed, w ∉ Set.range φ := by
    intro ed hed w hw ⟨z, hz⟩
    have hm := Finset.mem_inter.mp hed
    exact hno ed hm.1 hm.2 w hw ⟨z, hz⟩
  have hF_in : F ⊆ M ∪ C := by
    intro ed hed
    by_cases hM : ed ∈ M
    · exact Finset.mem_union_left _ hM
    · have hS : ed ∈ S' := (Finset.mem_union.mp (hF_sub hed)).resolve_left hM
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hed, Finset.mem_sdiff.mpr ⟨hS, hM⟩⟩)
  have hpos_cond : ∀ e ∈ P.posH0, e.2 ≠ .inl e.1 ∧ (∀ u, e.2 = .inr u → u ∈ P.U) ∧
      ∀ q, e.2 = .inl q → ∀ w : (SimpleGraph.fromRel fun x y => ∃ i, x = P.parent i ∧ y = Fin.natAdd P.numRoot i).Walk e.1 q, 3 * a + 10 < w.length := by
    intro e he
    refine ⟨P.posH0_ne e he, P.posH0_in_U e he, fun q hq w => ?_⟩
    exact P.girth_gt e he q hq w
  have hiso_app := hIso n P.numRoot P.numChild P.parent P.U P.posH0 E_U C φ P.hroot_pos P.parent_lt hpos_cond hEU_in_U hdisjU hC_disj
  have hM_eq : M = E_U ∪
      (Finset.univ.biUnion fun i => H1.rooted.graph.edgeFinset.image (Sym2.map fun z => z.elim (fun _ => φ (.inl (P.parent i))) fun u => if h : u = H1.special then φ (.inl (Fin.natAdd P.numRoot i)) else φ (.inr (.inl (i, ⟨u, h⟩))))) ∪
      (Finset.univ.biUnion fun e : P.posH0 => H0.rooted.graph.edgeFinset.image (Sym2.map fun z => z.elim (fun j => if j = 0 then φ (.inl e.1.1) else e.1.2.elim (φ ∘ .inl) id) fun u => φ (.inr (.inr (e, u))))) := by
    dsimp only [M, omegaEdges]
    rw [Finset.union_assoc]
    congr 1
    congr 1
    · refine Finset.biUnion_congr rfl fun i _ => ?_
      dsimp only [rootedCopyEdges]
      have hfn : (h1MapOf H1 H0 P φ i : Fin 1 ⊕ Fin H1.v → Fin n) =
          (fun z => z.elim (fun _ => φ (.inl (P.parent i))) fun u => if h : u = H1.special then φ (.inl (Fin.natAdd P.numRoot i)) else φ (.inr (.inl (i, ⟨u, h⟩)))) := by
        funext z; cases z with
        | inl j => rfl
        | inr u => by_cases h : u = H1.special <;> simp [h1MapOf, TreePattern.childIdx, Fin.natAdd, h]
      rw [hfn]
    · refine Finset.biUnion_congr rfl fun e _ => ?_
      dsimp only [rootedCopyEdges]
      have hfn : (h0MapOf H1 H0 P φ hdisjU e : Fin 2 ⊕ Fin H0.v → Fin n) =
          (fun z => z.elim (fun j => if j = 0 then φ (.inl e.1.1) else e.1.2.elim (φ ∘ .inl) id) fun u => φ (.inr (.inr (e, u)))) := by
        funext z; cases z with
        | inl j => fin_cases j <;> (cases he2 : e.1.2 <;> simp [h0MapOf, he2])
        | inr u => rfl
      rw [hfn]
  rw [← hM_eq] at hiso_app
  rcases hF_forb with ⟨x, _, f, rfl, hfr, hnot_ch⟩ | ⟨e0, he0, f, rfl, hfr⟩
  · have hf_copy : ∀ u w, H1.rooted.graph.Adj u w → (SimpleGraph.fromEdgeSet ((M ∪ C : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).Adj (f u) (f w) := by
      intro z1 z2 hadj
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      refine ⟨hF_in ?_, fun h => (H1.rooted.graph.ne_of_adj hadj) (f.injective h)⟩
      exact Finset.mem_image.mpr ⟨s(z1, z2), H1.rooted.graph.mem_edgeFinset.mpr hadj, rfl⟩
    rcases hiso_app.1 x f hf_copy hfr with ⟨c, hpc, hsp⟩
    exact hnot_ch c hpc hsp
  · have hf_copy : ∀ u w, H0.rooted.graph.Adj u w → (SimpleGraph.fromEdgeSet ((M ∪ C : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).Adj (f u) (f w) := by
      intro z1 z2 hadj
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      refine ⟨hF_in ?_, fun h => (H0.rooted.graph.ne_of_adj hadj) (f.injective h)⟩
      exact Finset.mem_image.mpr ⟨s(z1, z2), H0.rooted.graph.mem_edgeFinset.mpr hadj, rfl⟩
    have hneq := hiso_app.2 e0.1 e0.2 f (P.forbH0_ne e0 he0) (P.forbH0_in_U e0 he0) (P.forbH0_disj e0 he0).1
      (fun q hq => by have hd := (P.forbH0_disj e0 he0).2; rw [hq] at hd; exact hd) hf_copy
    apply hneq
    rw [Sym2.eq_iff]
    have ht_eq : e0.2.elim (φ ∘ .inl) id = (match e0.2 with | .inl q => φ (.inl q) | .inr u => u) := by
      cases e0.2 <;> rfl
    rw [ht_eq]
    rcases hfr with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h1, h0⟩

/-- Every finite family of sets contains a maximal pairwise-disjoint subfamily:
every nonempty set in F intersects at least one set in D. -/
private lemma max_pairwise_disjoint_finset {α : Type*} [DecidableEq α] (F : Finset (Finset α)) :
    ∃ D : Finset (Finset α), D ⊆ F ∧
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) ∧
      (∀ A ∈ F, A.Nonempty → ∃ B ∈ D, ¬Disjoint A B) := by
  let pd := F.powerset.filter fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B
  have hne : pd.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset F, by simp⟩⟩
  obtain ⟨D, hD_mem, hD_max⟩ := Finset.exists_max_image pd Finset.card hne
  have hDF : D ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hD_mem).1
  have hDpd : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hD_mem).2
  refine ⟨D, hDF, hDpd, ?_⟩
  intro A hAF hAne
  by_contra hnone; push Not at hnone
  have hA_not : A ∉ D := fun hm => by
    have hdis := hnone A hm
    rw [disjoint_self] at hdis
    exact hAne.ne_empty hdis
  have hpd' : ∀ X ∈ insert A D, ∀ Y ∈ insert A D, X ≠ Y → Disjoint X Y := by
    intro X hX Y hY hne'
    rcases Finset.mem_insert.mp hX with rfl | hXD <;> rcases Finset.mem_insert.mp hY with rfl | hYD
    · exact (hne' rfl).elim
    · exact hnone Y hYD
    · exact (hnone X hXD).symm
    · exact hDpd X hXD Y hYD hne'
  have hins_mem : insert A D ∈ pd := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAF hDF), hpd'⟩
  have hle := hD_max (insert A D) hins_mem
  rw [Finset.card_insert_of_notMem hA_not] at hle
  omega
private def freeEdges (n : ℕ) (U : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (offDiagPairs n).filter (fun e => ¬∀ w ∈ e, w ∈ U)

/-- No extra H1-copy beyond the planted children rooted at φ (.inl x) for x ∈ P.forbH1. -/
private def ForbH1At {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (G : SimpleGraph (Fin n)) (φ : OmegaV H1 H0 P ↪ Fin n) : Prop :=
  ∀ x ∈ P.forbH1, ∀ f : Fin 1 ⊕ Fin H1.v ↪ Fin n,
    IsCopyH1 H1 G f → f (.inl 0) = φ (.inl x) →
    ∃ c : Fin P.numChild, P.parent c = x ∧ f (.inr H1.special) = φ (.inl (P.childIdx c))

/-- No H0-copy (in either orientation) connecting any pair e0 ∈ P.forbH0. -/
private def ForbH0At {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (G : SimpleGraph (Fin n)) (φ : OmegaV H1 H0 P ↪ Fin n) : Prop :=
  ∀ e0 ∈ P.forbH0, ∀ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
    IsCopyH0 H0 G f →
    ¬((f (.inl 0) = φ (.inl e0.1) ∧ f (.inl 1) = (match e0.2 with | .inl q => φ (.inl q) | .inr u => u)) ∨
      (f (.inl 1) = φ (.inl e0.1) ∧ f (.inl 0) = (match e0.2 with | .inl q => φ (.inl q) | .inr u => u)))

/-- Full realization of a TreePattern P over fixed edges E_U on P.U and random edges S ⊆ freeEdges n P.U. -/
private def RealizePattern {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (E_U : Finset (Sym2 (Fin n))) (S : Finset (Sym2 (Fin n))) : Prop :=
  ∃ (φ : OmegaV H1 H0 P ↪ Fin n) (hdisj : ∀ z, φ z ∉ P.U),
    omegaEdges H1 H0 P φ hdisj ⊆ S ∧
    ForbH1At H1 H0 P (mkGraph (E_U ∪ S)) φ ∧
    ForbH0At H1 H0 P (mkGraph (E_U ∪ S)) φ

/-- Partition of V_free = univ \ U into R disjoint equal-sized blocks B_0, ..., B_{R-1}. -/
private noncomputable def vertexBlock {n : ℕ} (U : Finset (Fin n)) (R : ℕ) (r : Fin R) :
    Finset (Fin n) :=
  let Vfree := Finset.univ \ U
  let sB := Vfree.card / R
  let eqV : {u : Fin n // u ∈ Vfree} ≃ Fin Vfree.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe Vfree)
  Finset.univ.filter fun u => ∃ hu : u ∈ Vfree,
    r.val * sB ≤ (eqV ⟨u, hu⟩).val ∧ (eqV ⟨u, hu⟩).val < (r.val + 1) * sB

private lemma vertexBlock_not_in_U {n : ℕ} (U : Finset (Fin n)) (R : ℕ) (r : Fin R)
    {u : Fin n} (hu : u ∈ vertexBlock U R r) : u ∉ U := by
  classical
  simp only [vertexBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ⟨hf, _⟩
  exact (Finset.mem_sdiff.mp hf).2

private lemma vertexBlock_disjoint {n : ℕ} (U : Finset (Fin n)) (R : ℕ)
    {r1 r2 : Fin R} (hne : r1 ≠ r2) : Disjoint (vertexBlock U R r1) (vertexBlock U R r2) := by
  classical
  refine Finset.disjoint_left.mpr fun u h1 h2 => ?_
  simp only [vertexBlock, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases h1 with ⟨hu1, ha1, hb1⟩
  rcases h2 with ⟨hu2, ha2, hb2⟩
  have hlt : r1.val < r2.val ∨ r2.val < r1.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  rcases hlt with h | h
  · have : (r1.val + 1) * ((Finset.univ \ U).card / R) ≤ r2.val * ((Finset.univ \ U).card / R) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have : (r2.val + 1) * ((Finset.univ \ U).card / R) ≤ r1.val * ((Finset.univ \ U).card / R) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

private lemma card_vertexBlock {n : ℕ} (U : Finset (Fin n)) (R : ℕ) (r : Fin R) :
    (vertexBlock U R r).card = (Finset.univ \ U).card / R := by
  classical
  set Vfree := Finset.univ \ U
  set sB := Vfree.card / R
  let eqV : {u : Fin n // u ∈ Vfree} ≃ Fin Vfree.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe Vfree)
  have hmul_r : (r.val + 1) * sB = r.val * sB + sB := by ring
  have hbound : ∀ j : Fin sB, r.val * sB + j.val < Vfree.card := fun j => by
    have h1 : (r.val + 1) * sB ≤ R * sB := Nat.mul_le_mul_right sB r.isLt
    have h2 : R * sB ≤ Vfree.card := Nat.mul_div_le Vfree.card R
    have hj := j.isLt
    omega
  have hbij : (vertexBlock U R r).card = (Finset.univ : Finset (Fin sB)).card := by
    refine Finset.card_bij (fun u hu => ⟨(eqV ⟨u, (by
        simp only [vertexBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact hu.choose)⟩).val - r.val * sB, ?_⟩) ?_ ?_ ?_
    · simp only [vertexBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hs : r.val * sB ≤ (eqV ⟨u, hu.choose⟩).val ∧ (eqV ⟨u, hu.choose⟩).val < (r.val + 1) * sB :=
        hu.choose_spec
      omega
    · intro _ _; exact Finset.mem_univ _
    · intro u1 h1 u2 h2 heq
      simp only [vertexBlock, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have hs1 : r.val * sB ≤ (eqV ⟨u1, h1.choose⟩).val ∧ (eqV ⟨u1, h1.choose⟩).val < (r.val + 1) * sB :=
        h1.choose_spec
      have hs2 : r.val * sB ≤ (eqV ⟨u2, h2.choose⟩).val ∧ (eqV ⟨u2, h2.choose⟩).val < (r.val + 1) * sB :=
        h2.choose_spec
      have heq_idx : eqV ⟨u1, h1.choose⟩ = eqV ⟨u2, h2.choose⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (eqV.injective heq_idx)
    · intro j _
      let v := eqV.symm ⟨r.val * sB + j.val, hbound j⟩
      refine ⟨v.val, ?_, ?_⟩
      · simp only [vertexBlock, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨v.property, ?_, ?_⟩
        · change r.val * sB ≤ (eqV ⟨v.val, v.property⟩).val
          have heq' : eqV ⟨v.val, v.property⟩ = ⟨r.val * sB + j.val, hbound j⟩ := eqV.apply_symm_apply _
          rw [heq']; dsimp; omega
        · change (eqV ⟨v.val, v.property⟩).val < (r.val + 1) * sB
          have heq' : eqV ⟨v.val, v.property⟩ = ⟨r.val * sB + j.val, hbound j⟩ := eqV.apply_symm_apply _
          rw [heq']; dsimp; have := j.isLt; omega
      · ext; dsimp
        have heq' : eqV ⟨v.val, v.property⟩ = ⟨r.val * sB + j.val, hbound j⟩ := eqV.apply_symm_apply _
        simp only [v] at heq' ⊢; rw [heq']; dsimp; omega
  simpa [Finset.card_univ, Fintype.card_fin] using hbij

/-- Edge block E_block r: free edges with at least one endpoint in B_r and both in B_r ∪ U. -/
private noncomputable def edgeBlock {n : ℕ} (U : Finset (Fin n)) (R : ℕ) (r : Fin R) :
    Finset (Sym2 (Fin n)) :=
  (freeEdges n U).filter fun e =>
    (∃ w ∈ e, w ∈ vertexBlock U R r) ∧ (∀ w ∈ e, w ∈ vertexBlock U R r ∨ w ∈ U)

private lemma edgeBlock_subset_freeEdges {n : ℕ} (U : Finset (Fin n)) (R : ℕ) (r : Fin R) :
    edgeBlock U R r ⊆ freeEdges n U := Finset.filter_subset _ _

private lemma edgeBlock_disjoint {n : ℕ} (U : Finset (Fin n)) (R : ℕ)
    {r1 r2 : Fin R} (hne : r1 ≠ r2) : Disjoint (edgeBlock U R r1) (edgeBlock U R r2) := by
  refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
  have ⟨⟨w, hwe, hw1⟩, _⟩ := (Finset.mem_filter.mp h1).2
  have ⟨_, hw2U⟩ := (Finset.mem_filter.mp h2).2
  rcases hw2U w hwe with hw2 | hwU
  · exact Finset.disjoint_left.mp (vertexBlock_disjoint U R hne) hw1 hw2
  · exact vertexBlock_not_in_U U R r1 hw1 hwU

private lemma omegaEdges_subset_edgeBlock {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (R : ℕ) (r : Fin R)
    (φ : OmegaV H1 H0 P ↪ Fin n) (hB : ∀ z, φ z ∈ vertexBlock P.U R r) :
    omegaEdges H1 H0 P φ (fun z => vertexBlock_not_in_U P.U R r (hB z)) ⊆ edgeBlock P.U R r := by
  intro ed hed
  have hoff : ed ∈ offDiagPairs n := omegaEdges_sub_offDiag H1 H0 P φ _ hed
  have hmem_info : (∃ w ∈ ed, w ∈ vertexBlock P.U R r) ∧ (∀ w ∈ ed, w ∈ vertexBlock P.U R r ∨ w ∈ P.U) := by
    rcases Finset.mem_union.mp hed with h1 | h0
    · rcases Finset.mem_biUnion.mp h1 with ⟨c, _, hc⟩
      rcases Finset.mem_image.mp hc with ⟨e0, _, rfl⟩
      induction e0 using Sym2.ind with
      | _ z1 z2 =>
        have hrg : ∀ z : Fin 1 ⊕ Fin H1.v, h1MapOf H1 H0 P φ c z ∈ vertexBlock P.U R r := fun z => by
          cases z with
          | inl _ => rw [h1MapOf_inl]; exact hB _
          | inr u =>
            by_cases hs : u = H1.special
            · subst hs; rw [h1MapOf_inr_spec]; exact hB _
            · rw [h1MapOf_inr_ne H1 H0 P φ c hs]; exact hB _
        refine ⟨⟨h1MapOf H1 H0 P φ c z1, by simp, hrg z1⟩, fun w hw => ?_⟩
        simp only [Sym2.map_mk, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> exact Or.inl (hrg _)
    · rcases Finset.mem_biUnion.mp h0 with ⟨e, _, he⟩
      rcases Finset.mem_image.mp he with ⟨e0, he0m, rfl⟩
      induction e0 using Sym2.ind with
      | _ z1 z2 =>
        have hrg : ∀ z : Fin 2 ⊕ Fin H0.v,
            h0MapOf H1 H0 P φ (fun z => vertexBlock_not_in_U P.U R r (hB z)) e z ∈ vertexBlock P.U R r ∨
            h0MapOf H1 H0 P φ (fun z => vertexBlock_not_in_U P.U R r (hB z)) e z ∈ P.U := fun z => by
          cases z with
          | inr w => rw [h0MapOf_inr]; exact Or.inl (hB _)
          | inl i =>
            fin_cases i
            · dsimp only; rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, h0MapOf_inl0]; exact Or.inl (hB _)
            · dsimp only; rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, h0MapOf_inl1]
              cases he2 : e.val.2 with
              | inl _ => exact Or.inl (hB _)
              | inr u => exact Or.inr (P.posH0_in_U e.val e.property u he2)
        have hnot_both : (∃ w : Fin H0.v, z1 = .inr w ∨ z2 = .inr w) := by
          cases z1 with
          | inr w => exact ⟨w, Or.inl rfl⟩
          | inl i => cases z2 with
            | inr w => exact ⟨w, Or.inr rfl⟩
            | inl j => exact (H0.rooted.no_root_edge i j (H0.rooted.graph.mem_edgeFinset.mp he0m)).elim
        refine ⟨?_, fun w hw => ?_⟩
        · rcases hnot_both with ⟨w, rfl | rfl⟩
          · exact ⟨h0MapOf H1 H0 P φ (fun z => vertexBlock_not_in_U P.U R r (hB z)) e (.inr w), by simp, by rw [h0MapOf_inr]; exact hB _⟩
          · exact ⟨h0MapOf H1 H0 P φ (fun z => vertexBlock_not_in_U P.U R r (hB z)) e (.inr w), by simp, by rw [h0MapOf_inr]; exact hB _⟩
        · simp only [Sym2.map_mk, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> exact hrg _
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hoff, fun hall => ?_⟩, hmem_info⟩
  rcases hmem_info.1 with ⟨w, hwe, hwB⟩
  exact vertexBlock_not_in_U P.U R r hwB (hall w hwe)

/-- Positive realization inside block B_r. -/
private def PosInBlock {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (R : ℕ) (r : Fin R) (S : Finset (Sym2 (Fin n))) : Prop :=
  ∃ (φ : OmegaV H1 H0 P ↪ Fin n) (hB : ∀ z, φ z ∈ vertexBlock P.U R r),
    omegaEdges H1 H0 P φ (fun z => vertexBlock_not_in_U P.U R r (hB z)) ⊆ S

/-- Every endpoint of an edge in omegaEdges(φ) lies in range(φ) or in P.U. -/
private lemma omegaEdges_mem_range_or_U {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (φ : OmegaV H1 H0 P ↪ Fin n)
    (hdisj : ∀ z : OmegaV H1 H0 P, φ z ∉ P.U)
    {ed : Sym2 (Fin n)} (hed : ed ∈ omegaEdges H1 H0 P φ hdisj) {w : Fin n} (hw : w ∈ ed) :
    w ∈ Finset.univ.image φ ∨ w ∈ P.U := by
  rcases Finset.mem_union.mp hed with h1 | h0
  · rcases Finset.mem_biUnion.mp h1 with ⟨c, _, hc⟩
    rcases Finset.mem_image.mp hc with ⟨e0, _, rfl⟩
    rcases Sym2.mem_map.mp hw with ⟨x, _, rfl⟩
    left; cases x with
    | inl _ => rw [h1MapOf_inl]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    | inr u =>
      by_cases hs : u = H1.special
      · subst hs; rw [h1MapOf_inr_spec]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rw [h1MapOf_inr_ne H1 H0 P φ c hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rcases Finset.mem_biUnion.mp h0 with ⟨e, _, he⟩
    rcases Finset.mem_image.mp he with ⟨e0, _, rfl⟩
    rcases Sym2.mem_map.mp hw with ⟨x, _, rfl⟩
    cases x with
    | inr u => left; rw [h0MapOf_inr]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    | inl i =>
      fin_cases i
      · left; dsimp only; rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, h0MapOf_inl0]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · dsimp only; rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, h0MapOf_inl1]
        cases he2 : e.val.2 with
        | inl _ => left; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        | inr u => right; exact P.posH0_in_U e.val e.property u he2

private lemma card_OmegaV_pos {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) : 1 ≤ Fintype.card (OmegaV H1 H0 P) :=
  Fintype.card_pos_iff.mpr ⟨.inl ⟨0, by have := P.hroot_pos; omega⟩⟩

/-- Counting embeddings of α into B extending a given map on a subset T ⊆ α: ≤ |B|^(|α| - |T|). -/
private lemma card_emb_fixing_subset_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Finset β) (T : Finset α) (val : α → β)
    (S : Finset (α ↪ β)) (hS : ∀ f ∈ S, (∀ z, f z ∈ B) ∧ ∀ z ∈ T, f z = val z) :
    S.card ≤ B.card ^ (Fintype.card α - T.card) := by
  let Tc := (Finset.univ : Finset α) \ T
  have hTc : Tc.card = Fintype.card α - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hcard_fun : Fintype.card ({z : α // z ∈ Tc} → {u : β // u ∈ B}) = B.card ^ (Fintype.card α - T.card) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hTc]
  rw [← hcard_fun, ← Finset.card_univ, ← Finset.card_attach (s := S)]
  refine Finset.card_le_card_of_injOn
    (fun f => fun z : {z : α // z ∈ Tc} => ⟨f.val z.val, (hS f.val f.property).1 z.val⟩)
    (fun _ _ => Finset.mem_univ _) ?_
  intro f1 _ f2 _ heq
  apply Subtype.ext; ext z
  by_cases hz : z ∈ T
  · exact ((hS f1.val f1.property).2 z hz).trans ((hS f2.val f2.property).2 z hz).symm
  · have hzc : z ∈ Tc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
    exact congrArg Subtype.val (congrFun heq ⟨z, hzc⟩)

/-- Counting embeddings into B whose image covers φ1(W): ≤ |α|^|W| * |B|^(|α| - |W|). -/
private lemma card_emb_hitting_image_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Finset β) (φ1 : α ↪ β) (W : Finset α) (hWne : W.Nonempty)
    (S : Finset (α ↪ β))
    (hS : ∀ φ2 ∈ S, (∀ z, φ2 z ∈ B) ∧ ∀ z ∈ W, φ1 z ∈ Finset.univ.image (fun y => φ2 y)) :
    S.card ≤ (Fintype.card α) ^ W.card * B.card ^ (Fintype.card α - W.card) := by
  classical
  let InjW := Finset.univ.filter fun g : {z : α // z ∈ W} → α => Function.Injective g
  let val (g : {z : α // z ∈ W} → α) (z : α) : β :=
    if h : ∃ y : {y // y ∈ W}, g y = z then φ1 (Classical.choose h).val else φ1 (Classical.choose hWne)
  let fib (g : {z : α // z ∈ W} → α) : Finset (α ↪ β) :=
    S.filter fun φ2 => ∀ z ∈ Finset.univ.image g, φ2 z = val g z
  have hcov : S ⊆ InjW.biUnion fib := by
    intro φ2 hφ2
    have hall := (hS φ2 hφ2).2
    let g : {z : α // z ∈ W} → α := fun z =>
      Classical.choose (Finset.mem_image.mp (hall z.val z.property))
    have hg_spec : ∀ z : {z // z ∈ W}, φ2 (g z) = φ1 z.val := fun z =>
      (Classical.choose_spec (Finset.mem_image.mp (hall z.val z.property))).2
    have hg_inj : Function.Injective g := fun z1 z2 h =>
      Subtype.ext (φ1.injective ((hg_spec z1).symm.trans (by rw [h]; exact hg_spec z2)))
    refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_inj⟩,
      Finset.mem_filter.mpr ⟨hφ2, fun z hz => ?_⟩⟩
    rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
    have hex : ∃ y' : {y' // y' ∈ W}, g y' = g y := ⟨y, rfl⟩
    dsimp only [val]; rw [dif_pos hex]
    have heq_y : Classical.choose hex = y := hg_inj (Classical.choose_spec hex)
    rw [heq_y]; exact hg_spec y
  calc S.card
      ≤ (InjW.biUnion fib).card := Finset.card_le_card hcov
    _ ≤ ∑ g ∈ InjW, (fib g).card := Finset.card_biUnion_le
    _ ≤ ∑ g ∈ InjW, B.card ^ (Fintype.card α - W.card) := Finset.sum_le_sum fun g hg => by
        have hc := card_emb_fixing_subset_le B (Finset.univ.image g) (val g)
          (fib g) (fun φ2 hφ2 => ⟨(hS φ2 (Finset.mem_filter.mp hφ2).1).1, (Finset.mem_filter.mp hφ2).2⟩)
        rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hg).2,
            Finset.card_univ, Fintype.card_coe] at hc
        exact hc
    _ = InjW.card * B.card ^ (Fintype.card α - W.card) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Fintype.card α) ^ W.card * B.card ^ (Fintype.card α - W.card) := Nat.mul_le_mul_right _ (by
        calc InjW.card ≤ (Finset.univ : Finset ({z : α // z ∈ W} → α)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = (Fintype.card α) ^ W.card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe])

private lemma card_fin_emb_ge (sB : ℕ) :
    ∀ k : ℕ, ∏ j ∈ Finset.range k, (sB - j) ≤ (Finset.univ : Finset (Fin k ↪ Fin sB)).card := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hbi : (Finset.univ : Finset (Fin (k + 1) ↪ Fin sB)).card =
        ∑ g ∈ (Finset.univ : Finset (Fin k ↪ Fin sB)),
          ((Finset.univ : Finset (Fin sB)) \ Finset.univ.image g).card := by
      have : (Finset.univ : Finset (Fin (k + 1) ↪ Fin sB)).card =
          ((Finset.univ : Finset (Fin k ↪ Fin sB)).sigma fun g =>
            ((Finset.univ : Finset (Fin sB)) \ Finset.univ.image g)).card := by
        refine Finset.card_bij (fun f _ => ⟨⟨fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
            fun i j h => Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) (f.injective h))⟩,
            f ⟨k, Nat.lt_succ_self k⟩⟩) ?_ ?_ ?_
        · intro f _; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_sdiff, Finset.mem_image, true_and]
          rintro ⟨i, hi⟩
          have h1 := congrArg (Fin.val : Fin (k + 1) → ℕ) (f.injective hi)
          dsimp at h1; have := i.isLt; omega
        · intro f1 _ f2 _ heq; have hp := Sigma.mk.inj heq
          ext i; by_cases hi : i.val < k
          · exact congrArg Fin.val (congrArg (fun g : Fin k ↪ Fin sB => g ⟨i.val, hi⟩) hp.1)
          · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by change i.val = k; have := i.isLt; omega)
            rw [hik]; exact congrArg Fin.val (eq_of_heq hp.2)
        · intro ⟨g, u⟩ hgu
          have hu_not : u ∉ Finset.univ.image g := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hgu).2).2
          let f : Fin (k + 1) ↪ Fin sB :=
            ⟨fun i => if hi : i.val < k then g ⟨i.val, hi⟩ else u, fun i j h => by
              by_cases hi : i.val < k <;> by_cases hj : j.val < k
              · simp only [hi, hj, ↓reduceDIte] at h
                exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (g.injective h))
              · simp only [hi, hj, ↓reduceDIte] at h
                exact (hu_not (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, h⟩)).elim
              · simp only [hi, hj, ↓reduceDIte] at h
                exact (hu_not (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, h.symm⟩)).elim
              · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)⟩
          have h1 : (⟨fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
              fun i j h => Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) (f.injective h))⟩ : Fin k ↪ Fin sB) = g := by
            ext i; change (if hi : i.val < k then g ⟨i.val, hi⟩ else u).val = (g i).val
            rw [dif_pos i.isLt]
          have h2 : f ⟨k, Nat.lt_succ_self k⟩ = u := by
            change (if hi : k < k then g ⟨k, hi⟩ else u) = u
            rw [dif_neg (Nat.lt_irrefl k)]
          exact ⟨f, Finset.mem_univ _, Sigma.ext h1 (heq_of_eq h2)⟩
      simpa [Finset.card_sigma] using this
    rw [hbi]
    have hstep : (Finset.univ : Finset (Fin k ↪ Fin sB)).card * (sB - k) ≤
        ∑ g ∈ (Finset.univ : Finset (Fin k ↪ Fin sB)),
          ((Finset.univ : Finset (Fin sB)) \ Finset.univ.image g).card := by
      calc (Finset.univ : Finset (Fin k ↪ Fin sB)).card * (sB - k)
          = ∑ _g ∈ (Finset.univ : Finset (Fin k ↪ Fin sB)), (sB - k) := by simp
        _ ≤ _ := Finset.sum_le_sum fun g _ => by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_right _ ih) hstep

/-- Finset of all embeddings of OmegaV into vertex set B. -/
private noncomputable def embInBlock {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (B : Finset (Fin n)) : Finset (OmegaV H1 H0 P ↪ Fin n) :=
  letI := Classical.decPred (fun φ : OmegaV H1 H0 P ↪ Fin n => ∀ z, φ z ∈ B)
  Finset.univ.filter fun φ => ∀ z, φ z ∈ B

private lemma mem_embInBlock {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (B : Finset (Fin n)) (φ : OmegaV H1 H0 P ↪ Fin n) :
    φ ∈ embInBlock H1 H0 P B ↔ ∀ z, φ z ∈ B := by
  classical
  simp [embInBlock]

private noncomputable def posBlocks {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (R : ℕ) (S : Finset (Sym2 (Fin n))) : Finset (Fin R) :=
  letI := Classical.decPred (fun r : Fin R => PosInBlock H1 H0 P R r S)
  Finset.univ.filter (fun r : Fin R => PosInBlock H1 H0 P R r S)

private lemma mem_posBlocks {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (R : ℕ) (S : Finset (Sym2 (Fin n))) (r : Fin R) :
    r ∈ posBlocks H1 H0 P R S ↔ PosInBlock H1 H0 P R r S := by
  classical
  simp [posBlocks]

/-- Helper for Step 1: lower bound on |embInBlock|. -/
private lemma step1_block_emb_card_ge {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (B : Finset (Fin n))
    (hsB_ge : 2 * Fintype.card (OmegaV H1 H0 P) ≤ B.card) :
    ((B.card : ℝ) / 2) ^ Fintype.card (OmegaV H1 H0 P) ≤ ((embInBlock H1 H0 P B).card : ℝ) := by
  classical
  set vP := Fintype.card (OmegaV H1 H0 P)
  set sB := B.card
  let eqO : OmegaV H1 H0 P ≃ Fin vP := Fintype.equivFin _
  let eqB : Fin sB ≃ {u : Fin n // u ∈ B} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  have hcnt : ∏ j ∈ Finset.range vP, (sB - j) ≤ (embInBlock H1 H0 P B).card := by
    have hcard_emb : (Finset.univ : Finset (Fin vP ↪ Fin sB)).card ≤ (embInBlock H1 H0 P B).card :=
      Finset.card_le_card_of_injOn
        (fun g => ⟨fun z => (eqB (g (eqO z))).val, fun z1 z2 h =>
          eqO.injective (g.injective (eqB.injective (Subtype.ext h)))⟩)
        (fun g _ => (mem_embInBlock H1 H0 P B _).mpr fun z => (eqB (g (eqO z))).property)
        (fun g1 _ g2 _ heq => by
          ext i
          have h1 := congrArg (fun f : OmegaV H1 H0 P ↪ Fin n => f (eqO.symm i)) heq
          change (eqB (g1 (eqO (eqO.symm i)))).val = (eqB (g2 (eqO (eqO.symm i)))).val at h1
          rw [Equiv.apply_symm_apply] at h1
          exact congrArg Fin.val (eqB.injective (Subtype.ext h1)))
    exact (card_fin_emb_ge sB vP).trans hcard_emb
  calc ((sB : ℝ) / 2) ^ vP
      = ∏ _j ∈ Finset.range vP, ((sB : ℝ) / 2) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ j ∈ Finset.range vP, ((sB - j : ℕ) : ℝ) :=
        Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => by
          have hj_lt : j < vP := Finset.mem_range.mp hj
          have hsB_ge' : 2 * vP ≤ sB := hsB_ge
          rw [Nat.cast_sub (by omega : j ≤ sB)]
          have : (2 : ℝ) * (j : ℝ) ≤ (sB : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ sB)
          linarith
    _ = ((∏ j ∈ Finset.range vP, (sB - j) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((embInBlock H1 H0 P B).card : ℝ) := by exact_mod_cast hcnt

/-- Helper for Step 1: inner covariance sum bound for a fixed embedding φ1 in block r. -/
private lemma step1_block_inner_sum_le {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (ha : 1 ≤ a) (hab : a < b) (P : TreePattern a n) (R : ℕ) (r : Fin R)
    (hR_pos : 1 ≤ R) (hn_one : 1 ≤ n)
    (hsB_ge : 2 * Fintype.card (OmegaV H1 H0 P) ≤ (Finset.univ \ P.U).card / R)
    (hsB_lb : (n : ℝ) / (4 * (R : ℝ)) ≤ (((Finset.univ \ P.U).card / R : ℕ) : ℝ))
    (EmbB : Finset (OmegaV H1 H0 P ↪ Fin n))
    (hEmb_mem : ∀ φ, φ ∈ EmbB → ∀ z, φ z ∈ vertexBlock P.U R r)
    (hEmb_card_ge : ((((Finset.univ \ P.U).card / R : ℕ) : ℝ) / 2) ^ Fintype.card (OmegaV H1 H0 P) ≤ (EmbB.card : ℝ))
    (φ1 : OmegaV H1 H0 P ↪ Fin n) (hφ1 : φ1 ∈ EmbB) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    let eP : ℕ := P.numChild * H1.rooted.edgeCount + P.posH0.card * H0.rooted.edgeCount
    let hEmb_disj : ∀ (φ : OmegaV H1 H0 P ↪ Fin n), φ ∈ EmbB → ∀ z, φ z ∉ P.U :=
      fun φ hφ z => vertexBlock_not_in_U P.U R r (hEmb_mem φ hφ z)
    ∑ φ2 ∈ EmbB.attach,
      (p ^ ((omegaEdges H1 H0 P φ1 (hEmb_disj φ1 hφ1)) ∪
            (omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property))).card - p ^ (2 * eP)) ≤
    (EmbB.card : ℝ) * p ^ (2 * eP) *
      ((16 * (R : ℝ) * (Fintype.card (OmegaV H1 H0 P) : ℝ)) ^ (Fintype.card (OmegaV H1 H0 P)) *
        (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
  intro p eP hEmb_disj
  classical
  set vP := Fintype.card (OmegaV H1 H0 P)
  set B := vertexBlock P.U R r
  set sB := (Finset.univ \ P.U).card / R
  have hv_pos : 1 ≤ vP := card_OmegaV_pos H1 H0 P
  have hsB_eq : B.card = sB := card_vertexBlock P.U R r
  have hsB_ge' : 2 * vP ≤ sB := hsB_ge
  have hsB_one : 1 ≤ sB := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_one
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn_one
  have hsB_pos : (0 : ℝ) < (sB : ℝ) := by exact_mod_cast hsB_one
  have he_eq : ∀ (φ : OmegaV H1 H0 P ↪ Fin n) (hφ : φ ∈ EmbB), (omegaEdges H1 H0 P φ (hEmb_disj φ hφ)).card = eP :=
    fun φ hφ => card_omegaEdges H1 H0 P φ (hEmb_disj φ hφ)
  have hsub_E : ∀ (φ : OmegaV H1 H0 P ↪ Fin n) (hφ : φ ∈ EmbB),
      omegaEdges H1 H0 P φ (hEmb_disj φ hφ) ⊆ edgeBlock P.U R r :=
    fun φ hφ => omegaEdges_subset_edgeBlock H1 H0 P R r φ (hEmb_mem φ hφ)
  let E1 := omegaEdges H1 H0 P φ1 (hEmb_disj φ1 hφ1)
  have hE1c : E1.card = eP := he_eq φ1 hφ1
  let ovEmb := EmbB.attach.filter fun φ2 =>
    (Finset.univ.filter fun z : OmegaV H1 H0 P => φ1 z ∈ Finset.univ.image (fun y => φ2.val y)).Nonempty
  have hdrop_disj : ∑ φ2 ∈ EmbB.attach,
        (p ^ (E1 ∪ omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)).card - p ^ (2 * eP)) ≤
      ∑ φ2 ∈ ovEmb,
        p ^ (E1 ∪ omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)).card := by
    calc ∑ φ2 ∈ EmbB.attach,
          (p ^ (E1 ∪ omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)).card - p ^ (2 * eP))
        = ∑ φ2 ∈ ovEmb,
            (p ^ (E1 ∪ omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)).card - p ^ (2 * eP)) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun φ2 _ hnot => ?_
          have hW_e : ¬(Finset.univ.filter fun z : OmegaV H1 H0 P => φ1 z ∈ Finset.univ.image (fun y => φ2.val y)).Nonempty :=
            fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)
          have hdisjE : Disjoint E1 (omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)) := by
            refine Finset.disjoint_left.mpr fun ed h1 h2 => ?_
            have hed_free := edgeBlock_subset_freeEdges P.U R r (hsub_E φ1 hφ1 h1)
            have hnotU := (Finset.mem_filter.mp hed_free).2
            push Not at hnotU; rcases hnotU with ⟨w, hwe, hwU⟩
            have hw1 := (omegaEdges_mem_range_or_U H1 H0 P φ1 _ h1 hwe).resolve_right hwU
            have hw2 := (omegaEdges_mem_range_or_U H1 H0 P φ2.val _ h2 hwe).resolve_right hwU
            rcases Finset.mem_image.mp hw1 with ⟨z1, _, rfl⟩
            exact hW_e ⟨z1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩⟩
          rw [Finset.card_union_of_disjoint hdisjE, hE1c, he_eq φ2.val φ2.property, ← two_mul, sub_self]
      _ ≤ ∑ φ2 ∈ ovEmb, p ^ (E1 ∪ omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)).card :=
          Finset.sum_le_sum fun _ _ => sub_le_self _ (pow_nonneg hp0 _)
  let Wne : Finset (Finset (OmegaV H1 H0 P)) := Finset.univ.powerset.filter Finset.Nonempty
  have hpart_ov : ∑ φ2 ∈ ovEmb,
        p ^ (E1 ∪ omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)).card ≤
      ∑ W ∈ Wne,
        ((EmbB.filter fun φ2 : OmegaV H1 H0 P ↪ Fin n => ∀ z ∈ W, φ1 z ∈ Finset.univ.image (fun y => φ2 y)).card : ℝ) *
          (p ^ (2 * eP) * (n : ℝ) ^ (((a : ℝ) / (b : ℝ)) *
            ((E1.filter fun ed => ∀ w ∈ ed, w ∈ W.image φ1 ∨ w ∈ P.U).card : ℝ))) := by
    have hbyW : ∑ φ2 ∈ ovEmb,
          p ^ (E1 ∪ omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)).card =
        ∑ W ∈ Wne, ∑ φ2 ∈ ovEmb.filter (fun φ2 =>
            Finset.univ.filter (fun z : OmegaV H1 H0 P => φ1 z ∈ Finset.univ.image (fun y => φ2.val y)) = W),
          p ^ (E1 ∪ omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)).card := by
      rw [Finset.sum_fiberwise_of_maps_to]
      intro φ2 hφ2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (Finset.mem_filter.mp hφ2).2⟩
    rw [hbyW]; refine Finset.sum_le_sum fun W hW => ?_
    let EW := E1.filter fun ed => ∀ w ∈ ed, w ∈ W.image φ1 ∨ w ∈ P.U
    let termW : ℝ := p ^ (2 * eP) * (n : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (EW.card : ℝ))
    have hterm : ∀ φ2 ∈ ovEmb.filter (fun φ2 =>
          Finset.univ.filter (fun z : OmegaV H1 H0 P => φ1 z ∈ Finset.univ.image (fun y => φ2.val y)) = W),
        p ^ (E1 ∪ omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)).card ≤ termW := by
      intro φ2 hφ2
      have hWeq : Finset.univ.filter (fun z : OmegaV H1 H0 P => φ1 z ∈ Finset.univ.image (fun y => φ2.val y)) = W :=
        (Finset.mem_filter.mp hφ2).2
      let E2 := omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)
      have hE2c : E2.card = eP := he_eq φ2.val φ2.property
      have hinter_sub : E1 ∩ E2 ⊆ EW := by
        intro ed hed; rcases Finset.mem_inter.mp hed with ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨h1, fun w hwe => ?_⟩
        by_cases hwU : w ∈ P.U
        · exact Or.inr hwU
        · left
          have hw1 := (omegaEdges_mem_range_or_U H1 H0 P φ1 _ h1 hwe).resolve_right hwU
          have hw2 := (omegaEdges_mem_range_or_U H1 H0 P φ2.val _ h2 hwe).resolve_right hwU
          rcases Finset.mem_image.mp hw1 with ⟨z1, _, rfl⟩
          have hz1W : z1 ∈ W := hWeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩
          exact Finset.mem_image_of_mem _ hz1W
      have hcard_u : 2 * eP - EW.card ≤ (E1 ∪ E2).card := by
        have hu := Finset.card_union_add_card_inter E1 E2
        have hi := Finset.card_le_card hinter_sub
        omega
      have hEW_le : EW.card ≤ 2 * eP := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by omega)
      calc p ^ (E1 ∪ E2).card
          ≤ p ^ (2 * eP - EW.card) := pow_le_pow_of_le_one hp0 hp1 hcard_u
        _ = termW := by
            have h1 : p ^ (2 * eP - EW.card) * p ^ EW.card = p ^ (2 * eP) := by
              rw [← pow_add, Nat.sub_add_cancel hEW_le]
            have h2 : p ^ EW.card * (n : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (EW.card : ℝ)) = 1 := by
              dsimp only [p]
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
              have : (-(a : ℝ) / (b : ℝ)) * (EW.card : ℝ) + (a : ℝ) / (b : ℝ) * (EW.card : ℝ) = 0 := by ring
              rw [this, Real.rpow_zero]
            calc p ^ (2 * eP - EW.card)
                = p ^ (2 * eP - EW.card) * (p ^ EW.card * (n : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (EW.card : ℝ))) := by rw [h2, mul_one]
              _ = (p ^ (2 * eP - EW.card) * p ^ EW.card) * (n : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (EW.card : ℝ)) := by ring
              _ = termW := by rw [h1]
    have hcnt_le : (ovEmb.filter (fun φ2 =>
          Finset.univ.filter (fun z : OmegaV H1 H0 P => φ1 z ∈ Finset.univ.image (fun y => φ2.val y)) = W)).card ≤
        (EmbB.filter fun φ2 : OmegaV H1 H0 P ↪ Fin n => ∀ z ∈ W, φ1 z ∈ Finset.univ.image (fun y => φ2 y)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun φ2 hφ2 => ?_) (fun _ _ _ _ h => Subtype.ext h)
      refine Finset.mem_filter.mpr ⟨φ2.property, fun z hzW => ?_⟩
      have hWeq := (Finset.mem_filter.mp hφ2).2
      rw [← hWeq] at hzW; exact (Finset.mem_filter.mp hzW).2
    calc ∑ φ2 ∈ ovEmb.filter (fun φ2 =>
            Finset.univ.filter (fun z : OmegaV H1 H0 P => φ1 z ∈ Finset.univ.image (fun y => φ2.val y)) = W),
            p ^ (E1 ∪ omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)).card
        ≤ ∑ _φ2 ∈ ovEmb.filter (fun φ2 =>
            Finset.univ.filter (fun z : OmegaV H1 H0 P => φ1 z ∈ Finset.univ.image (fun y => φ2.val y)) = W), termW :=
          Finset.sum_le_sum hterm
      _ = ((ovEmb.filter (fun φ2 =>
            Finset.univ.filter (fun z : OmegaV H1 H0 P => φ1 z ∈ Finset.univ.image (fun y => φ2.val y)) = W)).card : ℝ) * termW := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((EmbB.filter fun φ2 : OmegaV H1 H0 P ↪ Fin n => ∀ z ∈ W, φ1 z ∈ Finset.univ.image (fun y => φ2 y)).card : ℝ) * termW :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt_le) (mul_nonneg (pow_nonneg hp0 _) (Real.rpow_nonneg hn_pos.le _))
  have hW_bound : ∀ W ∈ Wne,
      ((EmbB.filter fun φ2 : OmegaV H1 H0 P ↪ Fin n => ∀ z ∈ W, φ1 z ∈ Finset.univ.image (fun y => φ2 y)).card : ℝ) *
        (p ^ (2 * eP) * (n : ℝ) ^ (((a : ℝ) / (b : ℝ)) *
          ((E1.filter fun ed => ∀ w ∈ ed, w ∈ W.image φ1 ∨ w ∈ P.U).card : ℝ))) ≤
      (EmbB.card : ℝ) * p ^ (2 * eP) *
        ((8 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
    intro W hW
    have hWne : W.Nonempty := (Finset.mem_filter.mp hW).2
    let EW := E1.filter fun ed => ∀ w ∈ ed, w ∈ W.image φ1 ∨ w ∈ P.U
    have hcntW : (EmbB.filter fun φ2 : OmegaV H1 H0 P ↪ Fin n => ∀ z ∈ W, φ1 z ∈ Finset.univ.image (fun y => φ2 y)).card ≤
        vP ^ W.card * sB ^ (vP - W.card) := by
      have hc := card_emb_hitting_image_le B φ1 W hWne
        (EmbB.filter fun φ2 : OmegaV H1 H0 P ↪ Fin n => ∀ z ∈ W, φ1 z ∈ Finset.univ.image (fun y => φ2 y))
        (fun φ2 hφ2 => ⟨hEmb_mem φ2 (Finset.mem_filter.mp hφ2).1, (Finset.mem_filter.mp hφ2).2⟩)
      rwa [hsB_eq] at hc
    have hW_le_vP : W.card ≤ vP := by
      calc W.card ≤ (Finset.univ : Finset (OmegaV H1 H0 P)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = vP := Finset.card_univ
    have hcntW_r : ((EmbB.filter fun φ2 : OmegaV H1 H0 P ↪ Fin n => ∀ z ∈ W, φ1 z ∈ Finset.univ.image (fun y => φ2 y)).card : ℝ) ≤
        (EmbB.card : ℝ) * (2 : ℝ) ^ vP * ((vP : ℝ) / (sB : ℝ)) ^ W.card := by
      have h1 : ((EmbB.filter fun φ2 : OmegaV H1 H0 P ↪ Fin n => ∀ z ∈ W, φ1 z ∈ Finset.univ.image (fun y => φ2 y)).card : ℝ) ≤
          (vP : ℝ) ^ W.card * (sB : ℝ) ^ (vP - W.card) := by exact_mod_cast hcntW
      have h2 : (sB : ℝ) ^ (vP - W.card) = (sB : ℝ) ^ vP / (sB : ℝ) ^ W.card := by
        rw [eq_div_iff (pow_pos hsB_pos _).ne', ← pow_add, Nat.sub_add_cancel hW_le_vP]
      have h3 : (sB : ℝ) ^ vP = (2 : ℝ) ^ vP * ((sB : ℝ) / 2) ^ vP := by rw [div_pow]; field_simp
      calc ((EmbB.filter _).card : ℝ)
          ≤ (vP : ℝ) ^ W.card * ((2 : ℝ) ^ vP * ((sB : ℝ) / 2) ^ vP / (sB : ℝ) ^ W.card) := by rw [← h3, ← h2]; exact h1
        _ = ((sB : ℝ) / 2) ^ vP * (2 : ℝ) ^ vP * ((vP : ℝ) / (sB : ℝ)) ^ W.card := by rw [div_pow]; ring
        _ ≤ (EmbB.card : ℝ) * (2 : ℝ) ^ vP * ((vP : ℝ) / (sB : ℝ)) ^ W.card := by gcongr
    have hbal := treePattern_sub_balance H1 H0 ha hab P φ1 (hEmb_disj φ1 hφ1) W hWne
    have hbal' : (W.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (EW.card : ℝ) ≥ 1 / (b : ℝ) := hbal
    have hrpow_bal : (n : ℝ) ^ (-(W.card : ℝ)) * (n : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (EW.card : ℝ)) ≤
        (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
      rw [← Real.rpow_add hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_one) ?_
      rw [neg_div]; linarith
    have hv_div_sB : (vP : ℝ) / (sB : ℝ) ≤ 4 * (R : ℝ) * (vP : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hsB_pos hn_pos]
      have hRpos : (0 : ℝ) < 4 * (R : ℝ) := by positivity
      have := (div_le_iff₀ hRpos).mp hsB_lb
      have hvnn : (0 : ℝ) ≤ (vP : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow_le : ((vP : ℝ) / (sB : ℝ)) ^ W.card ≤
        (4 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(W.card : ℝ)) := by
      have hbase1 : (1 : ℝ) ≤ 4 * (R : ℝ) * (vP : ℝ) := by
        have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
        have h2 : (1 : ℝ) ≤ (vP : ℝ) := by exact_mod_cast hv_pos
        nlinarith
      calc ((vP : ℝ) / (sB : ℝ)) ^ W.card
          ≤ (4 * (R : ℝ) * (vP : ℝ) / (n : ℝ)) ^ W.card := pow_le_pow_left₀ (by positivity) hv_div_sB _
        _ = (4 * (R : ℝ) * (vP : ℝ)) ^ W.card * ((n : ℝ) ^ W.card)⁻¹ := by rw [div_pow, div_eq_mul_inv]
        _ = (4 * (R : ℝ) * (vP : ℝ)) ^ W.card * (n : ℝ) ^ (-(W.card : ℝ)) := by
            rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
        _ ≤ (4 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(W.card : ℝ)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase1 hW_le_vP) (Real.rpow_nonneg hn_pos.le _)
    calc ((EmbB.filter _).card : ℝ) * (p ^ (2 * eP) * (n : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (EW.card : ℝ)))
        ≤ ((EmbB.card : ℝ) * (2 : ℝ) ^ vP * ((vP : ℝ) / (sB : ℝ)) ^ W.card) *
            (p ^ (2 * eP) * (n : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (EW.card : ℝ))) :=
          mul_le_mul_of_nonneg_right hcntW_r (mul_nonneg (pow_nonneg hp0 _) (Real.rpow_nonneg hn_pos.le _))
      _ ≤ ((EmbB.card : ℝ) * (2 : ℝ) ^ vP * ((4 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(W.card : ℝ)))) *
            (p ^ (2 * eP) * (n : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (EW.card : ℝ))) := by gcongr
      _ = (EmbB.card : ℝ) * p ^ (2 * eP) * (8 * (R : ℝ) * (vP : ℝ)) ^ vP *
            ((n : ℝ) ^ (-(W.card : ℝ)) * (n : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (EW.card : ℝ))) := by
          rw [show (8 * (R : ℝ) * (vP : ℝ)) ^ vP = (2 : ℝ) ^ vP * (4 * (R : ℝ) * (vP : ℝ)) ^ vP by
            rw [← mul_pow]; congr 1; ring]
          ring
      _ ≤ (EmbB.card : ℝ) * p ^ (2 * eP) * (8 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
          gcongr
      _ = (EmbB.card : ℝ) * p ^ (2 * eP) * ((8 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by ring
  have hWne_card : (Wne.card : ℝ) ≤ (2 : ℝ) ^ vP := by
    have h1 : Wne.card ≤ 2 ^ vP := by
      calc Wne.card ≤ (Finset.univ : Finset (OmegaV H1 H0 P)).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ vP := by rw [Finset.card_powerset, Finset.card_univ]
    exact_mod_cast h1
  calc ∑ φ2 ∈ EmbB.attach,
        (p ^ (E1 ∪ omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)).card - p ^ (2 * eP))
      ≤ ∑ W ∈ Wne, _ := le_trans hdrop_disj hpart_ov
    _ ≤ ∑ _W ∈ Wne, ((EmbB.card : ℝ) * p ^ (2 * eP) *
          ((8 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)))) :=
        Finset.sum_le_sum hW_bound
    _ = (Wne.card : ℝ) * ((EmbB.card : ℝ) * p ^ (2 * eP) *
          ((8 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ vP * ((EmbB.card : ℝ) * p ^ (2 * eP) *
          ((8 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)))) :=
        mul_le_mul_of_nonneg_right hWne_card (by positivity)
    _ = (EmbB.card : ℝ) * p ^ (2 * eP) *
          ((16 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
        rw [show (16 * (R : ℝ) * (vP : ℝ)) ^ vP = (2 : ℝ) ^ vP * (8 * (R : ℝ) * (vP : ℝ)) ^ vP by
          rw [← mul_pow]; congr 1; ring]
        ring

/-- Step 1 (single block Chebyshev, abstract over EmbB to avoid Fintype whnf). -/
private lemma step1_single_block_chebyshev_aux {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (ha : 1 ≤ a) (hab : a < b) (P : TreePattern a n) (R : ℕ) (r : Fin R)
    (hR_pos : 1 ≤ R)
    (hU_le : 2 * P.U.card ≤ n)
    (hsB_ge : 2 * Fintype.card (OmegaV H1 H0 P) ≤ (Finset.univ \ P.U).card / R)
    (hsmall : (16 * (R : ℝ) * (Fintype.card (OmegaV H1 H0 P) : ℝ)) ^ (Fintype.card (OmegaV H1 H0 P)) *
      (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) ≤ 1 / 16)
    (EmbB : Finset (OmegaV H1 H0 P ↪ Fin n))
    (hEmb_mem : ∀ φ, φ ∈ EmbB → ∀ z, φ z ∈ vertexBlock P.U R r)
    (hEmb_card_ge : ((((Finset.univ \ P.U).card / R : ℕ) : ℝ) / 2) ^ Fintype.card (OmegaV H1 H0 P) ≤ (EmbB.card : ℝ)) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    bernoulliProb (edgeBlock P.U R r) p (fun S => ¬PosInBlock H1 H0 P R r S) ≤ 1 / 16 := by
  intro p
  set vP := Fintype.card (OmegaV H1 H0 P)
  set B := vertexBlock P.U R r
  set sB := (Finset.univ \ P.U).card / R
  set E := edgeBlock P.U R r
  have hv_pos : 1 ≤ vP := card_OmegaV_pos H1 H0 P
  have hsB_ge' : 2 * vP ≤ sB := hsB_ge
  have hsB_one : 1 ≤ sB := by omega
  have hn_one : 1 ≤ n := by
    have hV : 1 ≤ (Finset.univ \ P.U).card := by
      calc 1 = 1 * 1 := by ring
        _ ≤ R * sB := Nat.mul_le_mul hR_pos hsB_one
        _ ≤ (Finset.univ \ P.U).card := Nat.mul_div_le (Finset.univ \ P.U).card R
    have hVn : (Finset.univ \ P.U).card ≤ n := by
      calc (Finset.univ \ P.U).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card Finset.sdiff_subset
        _ = n := Fintype.card_fin n
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_one
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn_one
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hn_pos _
  have hsB_pos : (0 : ℝ) < (sB : ℝ) := by exact_mod_cast hsB_one
  have hsB_lb : (n : ℝ) / (4 * (R : ℝ)) ≤ (sB : ℝ) := by
    have hV_nat : n ≤ 2 * (Finset.univ \ P.U).card := by
      have hc : (Finset.univ \ P.U).card = n - P.U.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hdiv : (Finset.univ \ P.U).card ≤ (sB + 1) * R := by
      have h1 : R * sB + (Finset.univ \ P.U).card % R = (Finset.univ \ P.U).card :=
        Nat.div_add_mod (Finset.univ \ P.U).card R
      have h2 := Nat.mod_lt (Finset.univ \ P.U).card (by omega : 0 < R)
      have h3 : (sB + 1) * R = R * sB + R := by ring
      omega
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
    have hV_r : (n : ℝ) ≤ 2 * ((Finset.univ \ P.U).card : ℝ) := by exact_mod_cast hV_nat
    have hdiv_r : ((Finset.univ \ P.U).card : ℝ) ≤ ((sB : ℝ) + 1) * (R : ℝ) := by exact_mod_cast hdiv
    have hs1 : (1 : ℝ) ≤ (sB : ℝ) := by exact_mod_cast hsB_one
    have h2 : ((sB : ℝ) + 1) * (R : ℝ) ≤ 2 * (sB : ℝ) * (R : ℝ) := by nlinarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (R : ℝ))]; linarith
  have hEmb_disj : ∀ (φ : OmegaV H1 H0 P ↪ Fin n), φ ∈ EmbB → ∀ z, φ z ∉ P.U := fun φ hφ z =>
    vertexBlock_not_in_U P.U R r (hEmb_mem φ hφ z)
  let eP : ℕ := P.numChild * H1.rooted.edgeCount + P.posH0.card * H0.rooted.edgeCount
  have he_eq : ∀ (φ : OmegaV H1 H0 P ↪ Fin n) (hφ : φ ∈ EmbB), (omegaEdges H1 H0 P φ (hEmb_disj φ hφ)).card = eP :=
    fun φ hφ => card_omegaEdges H1 H0 P φ (hEmb_disj φ hφ)
  have hsub_E : ∀ (φ : OmegaV H1 H0 P ↪ Fin n) (hφ : φ ∈ EmbB), omegaEdges H1 H0 P φ (hEmb_disj φ hφ) ⊆ E :=
    fun φ hφ => omegaEdges_subset_edgeBlock H1 H0 P R r φ (hEmb_mem φ hφ)
  let X : Finset (Sym2 (Fin n)) → ℝ := fun S =>
    ∑ φ ∈ EmbB.attach, if omegaEdges H1 H0 P φ.val (hEmb_disj φ.val φ.property) ⊆ S then (1 : ℝ) else 0
  have hX_nonneg : ∀ S, 0 ≤ X S := fun S => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hmu_eq : ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * X S =
      (EmbB.card : ℝ) * p ^ eP := by
    simp only [X, Finset.mul_sum]; rw [Finset.sum_comm]
    calc ∑ φ ∈ EmbB.attach, ∑ S ∈ E.powerset,
            p ^ S.card * (1 - p) ^ (E.card - S.card) *
              (if omegaEdges H1 H0 P φ.val (hEmb_disj φ.val φ.property) ⊆ S then (1 : ℝ) else 0)
        = ∑ φ ∈ EmbB.attach, bernoulliProb E p (fun S => omegaEdges H1 H0 P φ.val (hEmb_disj φ.val φ.property) ⊆ S) := by
          refine Finset.sum_congr rfl fun φ _ => ?_
          unfold bernoulliProb; refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
      _ = ∑ φ ∈ EmbB.attach, p ^ (omegaEdges H1 H0 P φ.val (hEmb_disj φ.val φ.property)).card :=
          Finset.sum_congr rfl fun φ _ => bernoulliProb_subset_eq E _ (hsub_E φ.val φ.property) p
      _ = ∑ _φ ∈ EmbB.attach, p ^ eP := Finset.sum_congr rfl fun φ _ => by rw [he_eq φ.val φ.property]
      _ = (EmbB.card : ℝ) * p ^ eP := by simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  have hEmb_pos : (0 : ℝ) < (EmbB.card : ℝ) := lt_of_lt_of_le (pow_pos (by linarith) _) hEmb_card_ge
  have hmu_pos : 0 < ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * X S := by
    rw [hmu_eq]; exact mul_pos hEmb_pos (pow_pos hp_pos _)
  have hvar_le :
      (∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * (X S) ^ 2) -
        ((EmbB.card : ℝ) * p ^ eP) ^ 2 ≤
      ((EmbB.card : ℝ) * p ^ eP) ^ 2 *
        ((16 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
    have hex2_eq : ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * (X S) ^ 2 =
        ∑ φ1 ∈ EmbB.attach, ∑ φ2 ∈ EmbB.attach,
          p ^ ((omegaEdges H1 H0 P φ1.val (hEmb_disj φ1.val φ1.property)) ∪
               (omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property))).card := by
      have hsq : ∀ S, (X S) ^ 2 =
          ∑ φ1 ∈ EmbB.attach, ∑ φ2 ∈ EmbB.attach,
            if (omegaEdges H1 H0 P φ1.val (hEmb_disj φ1.val φ1.property) ∪
                omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property)) ⊆ S then (1 : ℝ) else 0 := by
        intro S; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun φ1 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun φ2 _ => ?_
        by_cases h1 : omegaEdges H1 H0 P φ1.val (hEmb_disj φ1.val φ1.property) ⊆ S <;>
        by_cases h2 : omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property) ⊆ S <;>
        simp only [h1, h2, Finset.union_subset_iff, and_self, and_false, false_and, ↓reduceIte,
          mul_one, mul_zero, zero_mul]
      simp_rw [hsq, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun φ1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun φ2 _ => ?_
      have hsubU := Finset.union_subset (hsub_E φ1.val φ1.property) (hsub_E φ2.val φ2.property)
      rw [← bernoulliProb_subset_eq E _ hsubU p]
      unfold bernoulliProb; refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    have hmu2_eq : ((EmbB.card : ℝ) * p ^ eP) ^ 2 =
        ∑ _φ1 ∈ EmbB.attach, ∑ _φ2 ∈ EmbB.attach, p ^ (2 * eP) := by
      simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      rw [mul_pow, ← pow_mul, mul_comm eP 2]; ring
    rw [hex2_eq, hmu2_eq, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc ∑ φ1 ∈ EmbB.attach, ∑ φ2 ∈ EmbB.attach,
            (p ^ ((omegaEdges H1 H0 P φ1.val (hEmb_disj φ1.val φ1.property)) ∪
                  (omegaEdges H1 H0 P φ2.val (hEmb_disj φ2.val φ2.property))).card - p ^ (2 * eP))
        ≤ ∑ _φ1 ∈ EmbB.attach, ((EmbB.card : ℝ) * p ^ (2 * eP) *
            ((16 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)))) :=
          Finset.sum_le_sum fun φ1 _ =>
            step1_block_inner_sum_le H1 H0 ha hab P R r hR_pos hn_one hsB_ge hsB_lb EmbB hEmb_mem hEmb_card_ge φ1.val φ1.property
      _ = (∑ _φ1 ∈ EmbB.attach, ∑ _φ2 ∈ EmbB.attach, p ^ (2 * eP)) *
            ((16 * (R : ℝ) * (vP : ℝ)) ^ vP * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
          rw [← hmu2_eq]
          simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          have hsq : ((EmbB.card : ℝ) * p ^ eP) ^ 2 = (EmbB.card : ℝ) * ((EmbB.card : ℝ) * p ^ (2 * eP)) := by
            rw [mul_pow, ← pow_mul, mul_comm eP 2]; ring
          rw [hsq]; ring
  have hcheb := bernoulliProb_chebyshev_zero E hp0 hp1 X hX_nonneg hmu_pos
  have hev_le : bernoulliProb E p (fun S => ¬PosInBlock H1 H0 P R r S) ≤
      bernoulliProb E p (fun S => X S = 0) := by
    refine bernoulliProb_mono E hp0 hp1 fun S _ hno => ?_
    change ∑ φ ∈ EmbB.attach, _ = 0
    refine Finset.sum_eq_zero fun φ _ => ?_
    rw [if_neg]; intro hsub
    exact hno ⟨φ.val, hEmb_mem φ.val φ.property, hsub⟩
  have hdiv_le :
      ((∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * (X S) ^ 2) -
        (∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * X S) ^ 2) /
      (∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) * X S) ^ 2 ≤ 1 / 16 := by
    rw [hmu_eq, div_le_iff₀ (sq_pos_of_pos (mul_pos hEmb_pos (pow_pos hp_pos _)))]
    exact le_trans hvar_le (by
      rw [mul_comm (1 / 16 : ℝ)]
      exact mul_le_mul_of_nonneg_left hsmall (sq_nonneg _))
  exact le_trans hev_le (le_trans hcheb hdiv_le)

/-- Step 1 (single block Chebyshev): P(¬PosInBlock r) ≤ 1/16. -/
private lemma step1_single_block_chebyshev {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (ha : 1 ≤ a) (hab : a < b) (P : TreePattern a n) (R : ℕ) (r : Fin R)
    (hR_pos : 1 ≤ R)
    (hU_le : 2 * P.U.card ≤ n)
    (hsB_ge : 2 * Fintype.card (OmegaV H1 H0 P) ≤ (Finset.univ \ P.U).card / R)
    (hsmall : (16 * (R : ℝ) * (Fintype.card (OmegaV H1 H0 P) : ℝ)) ^ (Fintype.card (OmegaV H1 H0 P)) *
      (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) ≤ 1 / 16) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    bernoulliProb (edgeBlock P.U R r) p (fun S => ¬PosInBlock H1 H0 P R r S) ≤ 1 / 16 := by
  have hsB_eq := card_vertexBlock P.U R r
  exact step1_single_block_chebyshev_aux H1 H0 ha hab P R r hR_pos hU_le hsB_ge hsmall
    (embInBlock H1 H0 P (vertexBlock P.U R r))
    (fun φ hφ => (mem_embInBlock H1 H0 P (vertexBlock P.U R r) φ).mp hφ)
    (by have h := step1_block_emb_card_ge H1 H0 P (vertexBlock P.U R r) (by rw [hsB_eq]; exact hsB_ge)
        rwa [hsB_eq] at h)

/-- Step 1 (multi-block independence): out of R = 2*m disjoint blocks,
P(< m blocks succeed) ≤ (1/4)^m. -/
private lemma step1_multi_block {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (ha : 1 ≤ a) (hab : a < b) (P : TreePattern a n) (m : ℕ) (hm_pos : 1 ≤ m)
    (hU_le : 2 * P.U.card ≤ n)
    (hsB_ge : 2 * Fintype.card (OmegaV H1 H0 P) ≤ (Finset.univ \ P.U).card / (2 * m))
    (hsmall : (16 * ((2 * m : ℕ) : ℝ) * (Fintype.card (OmegaV H1 H0 P) : ℝ)) ^ (Fintype.card (OmegaV H1 H0 P)) *
      (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) ≤ 1 / 16) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    bernoulliProb (freeEdges n P.U) p
      (fun S => (posBlocks H1 H0 P (2 * m) S).card < m) ≤
      (1 / 4 : ℝ) ^ m := by
  classical
  intro p
  set R := 2 * m
  have hR_pos : 1 ≤ R := by omega
  have hv_pos : 1 ≤ Fintype.card (OmegaV H1 H0 P) := card_OmegaV_pos H1 H0 P
  have hn_one : 1 ≤ n := by
    have hsB_ge' : 2 * Fintype.card (OmegaV H1 H0 P) ≤ (Finset.univ \ P.U).card / R := hsB_ge
    have hs1 : 1 ≤ (Finset.univ \ P.U).card / R := by omega
    have hV1 : 1 ≤ (Finset.univ \ P.U).card := by
      calc 1 = 1 * 1 := by ring
        _ ≤ R * ((Finset.univ \ P.U).card / R) := Nat.mul_le_mul hR_pos hs1
        _ ≤ (Finset.univ \ P.U).card := Nat.mul_div_le (Finset.univ \ P.U).card R
    have hVn : (Finset.univ \ P.U).card ≤ n := by
      calc (Finset.univ \ P.U).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card Finset.sdiff_subset
        _ = n := Fintype.card_fin n
    omega
  have hp0 : 0 ≤ p := Real.rpow_nonneg (by positivity) _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn_one
  let Km : Finset (Finset (Fin R)) := (Finset.univ : Finset (Fin R)).powerset.filter fun K => K.card = m
  have hcover : ∀ S ⊆ freeEdges n P.U,
      (posBlocks H1 H0 P R S).card < m →
      ∃ K ∈ Km, ∀ r ∈ K, ¬PosInBlock H1 H0 P R r S := by
    intro S _ hlt
    let failSet := Finset.univ.filter fun r : Fin R => ¬PosInBlock H1 H0 P R r S
    have hfail_ge : m ≤ failSet.card := by
      have hpos_eq : posBlocks H1 H0 P R S = Finset.univ.filter (fun r : Fin R => PosInBlock H1 H0 P R r S) := by
        ext r; simp [mem_posBlocks]
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R)))
        (p := fun r => PosInBlock H1 H0 P R r S)
      rw [← hpos_eq, Finset.card_univ, Fintype.card_fin] at hsum
      change (posBlocks H1 H0 P R S).card + failSet.card = R at hsum
      have hR_eq : R = 2 * m := rfl
      omega
    obtain ⟨K, hKf, hKc⟩ := Finset.exists_subset_card_eq hfail_ge
    exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hKc⟩,
      fun r hr => (Finset.mem_filter.mp (hKf hr)).2⟩
  have hunion : bernoulliProb (freeEdges n P.U) p
      (fun S => (posBlocks H1 H0 P R S).card < m) ≤
      ∑ K ∈ Km, bernoulliProb (freeEdges n P.U) p (fun S => ∀ r ∈ K, ¬PosInBlock H1 H0 P R r S) := by
    calc bernoulliProb (freeEdges n P.U) p _
        ≤ bernoulliProb (freeEdges n P.U) p (fun S => ∃ K ∈ Km, ∀ r ∈ K, ¬PosInBlock H1 H0 P R r S) :=
          bernoulliProb_mono (freeEdges n P.U) hp0 hp1 hcover
      _ ≤ ∑ K ∈ Km, bernoulliProb (freeEdges n P.U) p (fun S => ∀ r ∈ K, ¬PosInBlock H1 H0 P R r S) :=
          bernoulliProb_exists_le (freeEdges n P.U) hp0 hp1 Km _
  have hK_bound : ∀ K ∈ Km,
      bernoulliProb (freeEdges n P.U) p (fun S => ∀ r ∈ K, ¬PosInBlock H1 H0 P R r S) ≤ (1 / 16 : ℝ) ^ m := by
    intro K hK
    have hKc : K.card = m := (Finset.mem_filter.mp hK).2
    have hloc : ∀ r ∈ K, ∀ S : Finset (Sym2 (Fin n)),
        (¬PosInBlock H1 H0 P R r S) ↔ (¬PosInBlock H1 H0 P R r (S ∩ edgeBlock P.U R r)) := by
      intro r _ S; constructor
      · intro hno ⟨φ, hB, hsub⟩; exact hno ⟨φ, hB, hsub.trans Finset.inter_subset_left⟩
      · intro hno ⟨φ, hB, hsub⟩
        exact hno ⟨φ, hB, Finset.subset_inter hsub (omegaEdges_subset_edgeBlock H1 H0 P R r φ hB)⟩
    have hindep := bernoulliProb_indep_family (freeEdges n P.U) K (fun r => edgeBlock P.U R r)
      (fun r _ => edgeBlock_subset_freeEdges P.U R r)
      (fun r1 _ r2 _ hne => edgeBlock_disjoint P.U R hne)
      p (fun r S => ¬PosInBlock H1 H0 P R r S) hloc
    rw [hindep]
    calc ∏ r ∈ K, bernoulliProb (freeEdges n P.U) p (fun S => ¬PosInBlock H1 H0 P R r S)
        = ∏ r ∈ K, bernoulliProb (edgeBlock P.U R r) p (fun S => ¬PosInBlock H1 H0 P R r S) :=
          Finset.prod_congr rfl fun r hr =>
            bernoulliProb_restrict (freeEdges n P.U) (edgeBlock P.U R r)
              (edgeBlock_subset_freeEdges P.U R r) p _ (hloc r hr)
      _ ≤ ∏ _r ∈ K, (1 / 16 : ℝ) :=
          Finset.prod_le_prod (fun r _ => bernoulliProb_nonneg _ hp0 hp1 _) fun r _ =>
            step1_single_block_chebyshev H1 H0 ha hab P R r hR_pos hU_le hsB_ge hsmall
      _ = (1 / 16 : ℝ) ^ m := by rw [Finset.prod_const, hKc]
  have hKm_card : (Km.card : ℝ) ≤ (4 : ℝ) ^ m := by
    have h1 : Km.card ≤ 2 ^ (2 * m) := by
      calc Km.card ≤ (Finset.univ : Finset (Fin R)).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ (2 * m) := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    have h2 : (2 : ℕ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
    rw [h2] at h1; exact_mod_cast h1
  calc bernoulliProb (freeEdges n P.U) p _
      ≤ ∑ K ∈ Km, bernoulliProb (freeEdges n P.U) p (fun S => ∀ r ∈ K, ¬PosInBlock H1 H0 P R r S) := hunion
    _ ≤ ∑ _K ∈ Km, (1 / 16 : ℝ) ^ m := Finset.sum_le_sum hK_bound
    _ = (Km.card : ℝ) * (1 / 16 : ℝ) ^ m := by simp
    _ ≤ (4 : ℝ) ^ m * (1 / 16 : ℝ) ^ m := mul_le_mul_of_nonneg_right hKm_card (by positivity)
    _ = (1 / 4 : ℝ) ^ m := by rw [← mul_pow]; norm_num

/-- Step 2 (minimal witness + Harris decoupling):
conditioning on the first m succeeded blocks I_m and the least valid embedding φ_r in each B_r,
P(≥ m blocks succeed ∧ ¬RealizePattern) ≤ max_{I_m, φ} P_{E_free \ M}(AllDirty I_m φ). -/
private lemma step2_minimal_witness_harris (hH3 : H3) {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (E_U : Finset (Sym2 (Fin n))) (m : ℕ) (hm_pos : 1 ≤ m) (p B : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB0 : 0 ≤ B)
    (hDirty_le : ∀ (Im : Finset (Fin (2 * m))) (_ : Im.card = m)
      (φ : Fin (2 * m) → OmegaV H1 H0 P ↪ Fin n)
      (hφB : ∀ r ∈ Im, ∀ z, φ r z ∈ vertexBlock P.U (2 * m) r),
      let M := Im.biUnion fun r => if hr : r ∈ Im then
        omegaEdges H1 H0 P (φ r) (fun z => vertexBlock_not_in_U P.U (2 * m) r (hφB r hr z)) else ∅
      bernoulliProb (freeEdges n P.U \ M) p (fun S' =>
        ∀ r ∈ Im, ¬(ForbH1At H1 H0 P (mkGraph (E_U ∪ (M ∪ S'))) (φ r) ∧
                    ForbH0At H1 H0 P (mkGraph (E_U ∪ (M ∪ S'))) (φ r))) ≤ B) :
    bernoulliProb (freeEdges n P.U) p
      (fun S => m ≤ (posBlocks H1 H0 P (2 * m) S).card ∧
                ¬RealizePattern H1 H0 P E_U S) ≤ B := by
  classical
  set R := 2 * m
  set Ef := freeEdges n P.U
  let eqEmb : (OmegaV H1 H0 P ↪ Fin n) ≃ Fin (Fintype.card (OmegaV H1 H0 P ↪ Fin n)) :=
    Fintype.equivFin _
  let embLt : (OmegaV H1 H0 P ↪ Fin n) → (OmegaV H1 H0 P ↪ Fin n) → Prop :=
    fun f1 f2 => eqEmb f1 < eqEmb f2
  -- Canonical minimal witness map on S ⊆ Ef with ≥ m succeeded blocks
  let goodBlocks : Finset (Sym2 (Fin n)) → Finset (Fin R) := fun S => posBlocks H1 H0 P R S
  -- First m elements of goodBlocks S (in standard Fin R order)
  let firstM : Finset (Sym2 (Fin n)) → Finset (Fin R) := fun S =>
    ((goodBlocks S).sort (· ≤ ·) |>.take m).toFinset
  have hfirstM_sub : ∀ S, firstM S ⊆ goodBlocks S := fun S r hr => by
    have hm := List.mem_toFinset.mp hr
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hm)
  have hfirstM_card : ∀ S, m ≤ (goodBlocks S).card → (firstM S).card = m := by
    intro S hm
    have hnd : ((goodBlocks S).sort (· ≤ ·)).Nodup := (goodBlocks S).sort_nodup (· ≤ ·)
    have hlen : ((goodBlocks S).sort (· ≤ ·)).length = (goodBlocks S).card := Finset.length_sort (· ≤ ·)
    rw [List.toFinset_card_of_nodup (hnd.take), List.length_take, hlen, min_eq_left hm]
  have hfirstM_prefix : ∀ S, m ≤ (goodBlocks S).card →
      ∀ r1 ∈ goodBlocks S, ∀ r2 ∈ firstM S, r1 < r2 → r1 ∈ firstM S := by
    intro S hm r1 hr1 r2 hr2 hlt
    let L := (goodBlocks S).sort (· ≤ ·)
    have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (goodBlocks S) (· ≤ ·)
    have h1L : r1 ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hr1
    have h2T : r2 ∈ L.take m := List.mem_toFinset.mp hr2
    rw [List.mem_iff_getElem] at h1L h2T
    rcases h1L with ⟨i1, hi1, hr1_eq⟩
    rcases h2T with ⟨i2, hi2, hr2_eq⟩
    have hi2_min : i2 < min m L.length := by rwa [List.length_take] at hi2
    have hi2_L : i2 < L.length := lt_of_lt_of_le hi2_min (Nat.min_le_right _ _)
    have hi2_m : i2 < m := lt_of_lt_of_le hi2_min (Nat.min_le_left _ _)
    have hr2_L : L[i2]'hi2_L = r2 := by simpa [List.getElem_take] using hr2_eq
    have hi1_lt : i1 < i2 := by
      by_contra hge; push Not at hge
      rcases lt_or_eq_of_le hge with hgt | heq
      · have hle := List.pairwise_iff_getElem.mp hsorted i2 i1 hi2_L hi1 hgt
        rw [hr2_L, hr1_eq] at hle; exact not_lt_of_ge hle hlt
      · subst heq; rw [hr2_L] at hr1_eq; exact ne_of_lt hlt hr1_eq.symm
    refine List.mem_toFinset.mpr ?_
    rw [List.mem_iff_getElem]
    exact ⟨i1, by rw [List.length_take]; exact Nat.lt_min.mpr ⟨lt_trans hi1_lt hi2_m, hi1⟩,
      by rw [List.getElem_take]; exact hr1_eq⟩
  -- Valid witness type WData: (Im, φ) on Fin R
  let ValidW : Finset (Finset (Fin R) × (Fin R → OmegaV H1 H0 P ↪ Fin n)) :=
    Finset.univ.filter fun w => w.1.card = m ∧ ∀ r ∈ w.1, ∀ z, w.2 r z ∈ vertexBlock P.U R r
  by_cases hNonemptyEmb : Nonempty (OmegaV H1 H0 P ↪ Fin n)
  · rcases hNonemptyEmb with ⟨φ_def⟩
    let IsMin : (Finset (Fin R) × (Fin R → OmegaV H1 H0 P ↪ Fin n)) → Finset (Sym2 (Fin n)) → Prop :=
      fun w S =>
        w ∈ ValidW ∧
        (∀ r ∈ w.1, ∃ hB : ∀ z, w.2 r z ∈ vertexBlock P.U R r,
          omegaEdges H1 H0 P (w.2 r) (fun z => vertexBlock_not_in_U P.U R r (hB z)) ⊆ S) ∧
        (∀ r1 : Fin R, (∃ r2 ∈ w.1, r1 < r2) → r1 ∉ w.1 → ¬PosInBlock H1 H0 P R r1 S) ∧
        (∀ r ∈ w.1, ∀ ψ : OmegaV H1 H0 P ↪ Fin n, embLt ψ (w.2 r) →
          ∀ hB : ∀ z, ψ z ∈ vertexBlock P.U R r,
            ¬(omegaEdges H1 H0 P ψ (fun z => vertexBlock_not_in_U P.U R r (hB z)) ⊆ S)) ∧
        (∀ r ∉ w.1, w.2 r = φ_def)
    have hex_min : ∀ S, m ≤ (goodBlocks S).card → ∃ w ∈ ValidW, IsMin w S := by
      intro S hm
      let Im := firstM S
      have hIm_card : Im.card = m := hfirstM_card S hm
      have hmin_emb : ∀ r ∈ Im, ∃ φ : OmegaV H1 H0 P ↪ Fin n,
          (∃ hB : ∀ z, φ z ∈ vertexBlock P.U R r,
            omegaEdges H1 H0 P φ (fun z => vertexBlock_not_in_U P.U R r (hB z)) ⊆ S) ∧
          (∀ ψ : OmegaV H1 H0 P ↪ Fin n, embLt ψ φ →
            ∀ hB : ∀ z, ψ z ∈ vertexBlock P.U R r,
              ¬(omegaEdges H1 H0 P ψ (fun z => vertexBlock_not_in_U P.U R r (hB z)) ⊆ S)) := by
        intro r hr
        have hpos : PosInBlock H1 H0 P R r S := (mem_posBlocks H1 H0 P R S r).mp (hfirstM_sub S hr)
        let Cands := Finset.univ.filter fun φ : OmegaV H1 H0 P ↪ Fin n =>
          ∃ hB : ∀ z, φ z ∈ vertexBlock P.U R r,
            omegaEdges H1 H0 P φ (fun z => vertexBlock_not_in_U P.U R r (hB z)) ⊆ S
        have hne : Cands.Nonempty := by
          rcases hpos with ⟨φ, hB, hsub⟩
          exact ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hsub⟩⟩
        obtain ⟨φ, hφC, hφmin⟩ := Finset.exists_min_image Cands (fun f => (eqEmb f).val) hne
        refine ⟨φ, (Finset.mem_filter.mp hφC).2, fun ψ hlt hB hsub => ?_⟩
        have hle := hφmin ψ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hsub⟩)
        exact not_lt_of_ge hle hlt
      let φf : Fin R → OmegaV H1 H0 P ↪ Fin n := fun r =>
        if hr : r ∈ Im then Classical.choose (hmin_emb r hr) else φ_def
      have hwV : (Im, φf) ∈ ValidW := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIm_card, fun r hr z => ?_⟩
        simp only [φf, dif_pos hr]
        exact (Classical.choose_spec (hmin_emb r hr)).1.choose z
      refine ⟨(Im, φf), hwV, hwV, ?_, ?_, ?_, ?_⟩
      · intro r hr; simp only [φf, dif_pos hr]; exact (Classical.choose_spec (hmin_emb r hr)).1
      · intro r1 ⟨r2, hr2, hlt⟩ hr1_not hpos
        exact hr1_not (hfirstM_prefix S hm r1 ((mem_posBlocks H1 H0 P R S r1).mpr hpos) r2 hr2 hlt)
      · intro r hr ψ hlt; simp only [φf, dif_pos hr] at hlt ⊢
        exact (Classical.choose_spec (hmin_emb r hr)).2 ψ hlt
      · intro r hr; simp only [φf, dif_neg hr]
    -- IsMin w S is unique for each S!
    have huniq_min : ∀ S w1 w2, IsMin w1 S → IsMin w2 S → w1 = w2 := by
      intro S w1 w2 h1 h2
      have h1_eq : w1.1 = w2.1 := by
        have hcard1 : w1.1.card = m := (Finset.mem_filter.mp h1.1).2.1
        have hcard2 : w2.1.card = m := (Finset.mem_filter.mp h2.1).2.1
        by_contra hne
        -- Suppose w1.1 ≠ w2.1; since both have size m, each has an element not in the other.
        have hex1 : (w1.1 \ w2.1).Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
          exact hne (Finset.eq_of_subset_of_card_le he (by omega))
        have hex2 : (w2.1 \ w1.1).Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
          exact hne (Finset.eq_of_subset_of_card_le he (by omega)).symm
        set a1 := (w1.1 \ w2.1).min' hex1
        set a2 := (w2.1 \ w1.1).min' hex2
        have ha1 : a1 ∈ w1.1 ∧ a1 ∉ w2.1 := Finset.mem_sdiff.mp (Finset.min'_mem _ hex1)
        have ha2 : a2 ∈ w2.1 ∧ a2 ∉ w1.1 := Finset.mem_sdiff.mp (Finset.min'_mem _ hex2)
        have hne_a : a1 ≠ a2 := fun h => ha1.2 (by rw [h]; exact ha2.1)
        rcases lt_or_gt_of_ne hne_a with hlt | hgt
        · rcases h1.2.1 a1 ha1.1 with ⟨hB, hsub⟩
          exact h2.2.2.1 a1 ⟨a2, ha2.1, hlt⟩ ha1.2 ⟨w1.2 a1, hB, hsub⟩
        · rcases h2.2.1 a2 ha2.1 with ⟨hB, hsub⟩
          exact h1.2.2.1 a2 ⟨a1, ha1.1, hgt⟩ ha2.2 ⟨w2.2 a2, hB, hsub⟩
      refine Prod.ext h1_eq ?_
      funext r
      by_cases hr : r ∈ w1.1
      · have hr2 : r ∈ w2.1 := h1_eq ▸ hr
        by_contra hne
        have hne_e : eqEmb (w1.2 r) ≠ eqEmb (w2.2 r) := fun h => hne (eqEmb.injective h)
        rcases lt_or_gt_of_ne hne_e with hlt | hgt
        · rcases h1.2.1 r hr with ⟨hB, hsub⟩
          exact h2.2.2.2.1 r hr2 (w1.2 r) hlt hB hsub
        · rcases h2.2.1 r hr2 with ⟨hB, hsub⟩
          exact h1.2.2.2.1 r hr (w2.2 r) hgt hB hsub
      · have hr2 : r ∉ w2.1 := h1_eq ▸ hr
        exact (h1.2.2.2.2 r hr).trans (h2.2.2.2.2 r hr2).symm
    -- Bound P(IsMin w S ∧ ¬RealizePattern) ≤ P(IsMin w S) * B using Harris on Ef \ M
    have hper_w : ∀ w ∈ ValidW,
        bernoulliProb Ef p (fun S => IsMin w S ∧ ¬RealizePattern H1 H0 P E_U S) ≤
          bernoulliProb Ef p (IsMin w) * B := by
      intro w hwV
      have hw_card : w.1.card = m := (Finset.mem_filter.mp hwV).2.1
      have hwB : ∀ r ∈ w.1, ∀ z, w.2 r z ∈ vertexBlock P.U R r := (Finset.mem_filter.mp hwV).2.2
      let M : Finset (Sym2 (Fin n)) := w.1.biUnion fun r =>
        if hr : r ∈ w.1 then
          omegaEdges H1 H0 P (w.2 r) (fun z => vertexBlock_not_in_U P.U R r (hwB r hr z))
        else ∅
      have hM_sub : M ⊆ Ef := by
        refine Finset.biUnion_subset.mpr fun r hr => ?_
        rw [dif_pos hr]
        exact (omegaEdges_subset_edgeBlock H1 H0 P R r (w.2 r) (hwB r hr)).trans
          (edgeBlock_subset_freeEdges P.U R r)
      let NoEarlier_full : Finset (Sym2 (Fin n)) → Prop := fun S =>
        (∀ r1 : Fin R, (∃ r2 ∈ w.1, r1 < r2) → r1 ∉ w.1 → ¬PosInBlock H1 H0 P R r1 S) ∧
        (∀ r ∈ w.1, ∀ ψ : OmegaV H1 H0 P ↪ Fin n, embLt ψ (w.2 r) →
          ∀ hB : ∀ z, ψ z ∈ vertexBlock P.U R r,
            ¬(omegaEdges H1 H0 P ψ (fun z => vertexBlock_not_in_U P.U R r (hB z)) ⊆ S)) ∧
        (∀ r ∉ w.1, w.2 r = φ_def)
      let AllDirty_full : Finset (Sym2 (Fin n)) → Prop := fun S =>
        ∀ r ∈ w.1, ¬(ForbH1At H1 H0 P (mkGraph (E_U ∪ S)) (w.2 r) ∧
                     ForbH0At H1 H0 P (mkGraph (E_U ∪ S)) (w.2 r))
      let NoEarlier : Finset (Sym2 (Fin n)) → Prop := fun S' => NoEarlier_full (M ∪ S')
      let AllDirty : Finset (Sym2 (Fin n)) → Prop := fun S' => AllDirty_full (M ∪ S')
      have hNoE_dec : IsDecreasing NoEarlier := by
        intro S1 S2 h12 ⟨h1, h2, h3⟩
        have hU12 : M ∪ S1 ⊆ M ∪ S2 := Finset.union_subset_union_right h12
        refine ⟨fun r1 hr1 hnot ⟨ψ, hB, hsub⟩ => h1 r1 hr1 hnot ⟨ψ, hB, hsub.trans hU12⟩,
                fun r hr ψ hlt hB hsub => h2 r hr ψ hlt hB (hsub.trans hU12), h3⟩
      have hDirty_inc : IsIncreasing AllDirty := by
        intro S1 S2 h12 hD r hr hclean
        apply hD r hr
        have hsubG : ∀ u v : Fin n,
            (mkGraph (E_U ∪ (M ∪ S1))).Adj u v → (mkGraph (E_U ∪ (M ∪ S2))).Adj u v := by
          intro u v hadj; rw [mkGraph_adj] at hadj ⊢
          exact ⟨(Finset.union_subset_union_right (Finset.union_subset_union_right h12)) hadj.1, hadj.2⟩
        exact ⟨fun x hx f hcopy hroot => hclean.1 x hx f (fun z1 z2 h => hsubG _ _ (hcopy z1 z2 h)) hroot,
               fun e0 he0 f hcopy hroots => hclean.2 e0 he0 f (fun z1 z2 h => hsubG _ _ (hcopy z1 z2 h)) hroots⟩
      have hIsMin_iff : ∀ S : Finset (Sym2 (Fin n)),
          IsMin w S ↔ M ⊆ S ∧ NoEarlier_full S := by
        intro S; constructor
        · intro h
          have hMS : M ⊆ S := Finset.biUnion_subset.mpr fun r hr => by
            rw [dif_pos hr]
            rcases h.2.1 r hr with ⟨_, hsub⟩; exact hsub
          exact ⟨hMS, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
        · rintro ⟨hMS, h1, h2, h3⟩
          refine ⟨hwV, fun r hr => ⟨hwB r hr, ?_⟩, h1, h2, h3⟩
          have hsubM : omegaEdges H1 H0 P (w.2 r) (fun z => vertexBlock_not_in_U P.U R r (hwB r hr z)) ⊆ M := by
            have := Finset.subset_biUnion_of_mem (fun r =>
              if hr : r ∈ w.1 then omegaEdges H1 H0 P (w.2 r) (fun z => vertexBlock_not_in_U P.U R r (hwB r hr z)) else ∅) hr
            simpa [dif_pos hr] using this
          exact hsubM.trans hMS
      have hImp : ∀ S ⊆ Ef, (IsMin w S ∧ ¬RealizePattern H1 H0 P E_U S) →
          M ⊆ S ∧ (NoEarlier_full S ∧ AllDirty_full S) := by
        intro S _ ⟨hmin, hnoR⟩
        rcases (hIsMin_iff S).mp hmin with ⟨hMS, hnoE⟩
        refine ⟨hMS, hnoE, fun r hr hclean => hnoR ?_⟩
        refine ⟨w.2 r, fun z => vertexBlock_not_in_U P.U R r (hwB r hr z), ?_, hclean.1, hclean.2⟩
        rcases hmin.2.1 r hr with ⟨_, hsub⟩; exact hsub
      have hcond_both := bernoulliProb_cond_subset Ef M hM_sub p (fun S => NoEarlier_full S ∧ AllDirty_full S)
      have hcond_min := bernoulliProb_cond_subset Ef M hM_sub p NoEarlier_full
      have hmin_eq : bernoulliProb Ef p (IsMin w) = p ^ M.card * bernoulliProb (Ef \ M) p NoEarlier := by
        rw [← hcond_min]
        exact bernoulliProb_congr Ef p fun S _ => hIsMin_iff S
      have hhar := bernoulliProb_harris_inc_dec hH3 (Ef \ M) hp0 hp1 hDirty_inc hNoE_dec
      have hcomm : bernoulliProb (Ef \ M) p (fun S' => NoEarlier S' ∧ AllDirty S') =
          bernoulliProb (Ef \ M) p (fun S' => AllDirty S' ∧ NoEarlier S') :=
        bernoulliProb_congr (Ef \ M) p fun S' _ => and_comm
      have hDB := hDirty_le w.1 hw_card w.2 hwB
      calc bernoulliProb Ef p (fun S => IsMin w S ∧ ¬RealizePattern H1 H0 P E_U S)
          ≤ bernoulliProb Ef p (fun S => M ⊆ S ∧ (NoEarlier_full S ∧ AllDirty_full S)) :=
            bernoulliProb_mono Ef hp0 hp1 hImp
        _ = p ^ M.card * bernoulliProb (Ef \ M) p (fun S' => NoEarlier S' ∧ AllDirty S') := hcond_both
        _ = p ^ M.card * bernoulliProb (Ef \ M) p (fun S' => AllDirty S' ∧ NoEarlier S') := by rw [hcomm]
        _ ≤ p ^ M.card * (bernoulliProb (Ef \ M) p AllDirty * bernoulliProb (Ef \ M) p NoEarlier) :=
            mul_le_mul_of_nonneg_left hhar (pow_nonneg hp0 _)
        _ = (p ^ M.card * bernoulliProb (Ef \ M) p NoEarlier) * bernoulliProb (Ef \ M) p AllDirty := by ring
        _ = bernoulliProb Ef p (IsMin w) * bernoulliProb (Ef \ M) p AllDirty := by rw [← hmin_eq]
        _ ≤ bernoulliProb Ef p (IsMin w) * B :=
            mul_le_mul_of_nonneg_left hDB (bernoulliProb_nonneg Ef hp0 hp1 _)
    -- Sum over all w ∈ ValidW (disjoint events IsMin w!)
    have hsum_le1 : ∑ w ∈ ValidW, bernoulliProb Ef p (IsMin w) ≤ 1 := by
      have hsum_eq : ∑ w ∈ ValidW, bernoulliProb Ef p (IsMin w) =
          bernoulliProb Ef p (fun S => ∃ w ∈ ValidW, IsMin w S) := by
        unfold bernoulliProb
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hex : ∃ w ∈ ValidW, IsMin w S
        · rcases hex with ⟨w0, hw0, hmin0⟩
          rw [if_pos ⟨w0, hw0, hmin0⟩]
          rw [Finset.sum_eq_single w0]
          · rw [if_pos hmin0]
          · intro w _ hne; rw [if_neg]; intro hmin; exact hne (huniq_min S w w0 hmin hmin0)
          · intro hnot; exact (hnot hw0).elim
        · rw [if_neg hex]
          refine Finset.sum_eq_zero fun w hw => ?_
          rw [if_neg]; intro hmin; exact hex ⟨w, hw, hmin⟩
      rw [hsum_eq]; exact bernoulliProb_le_one Ef hp0 hp1 _
    calc bernoulliProb Ef p (fun S => m ≤ (goodBlocks S).card ∧ ¬RealizePattern H1 H0 P E_U S)
        ≤ bernoulliProb Ef p (fun S => ∃ w ∈ ValidW, IsMin w S ∧ ¬RealizePattern H1 H0 P E_U S) :=
          bernoulliProb_mono Ef hp0 hp1 fun S _ ⟨hm, hnoR⟩ =>
            let ⟨w, hwV, hmin⟩ := hex_min S hm; ⟨w, hwV, hmin, hnoR⟩
      _ ≤ ∑ w ∈ ValidW, bernoulliProb Ef p (fun S => IsMin w S ∧ ¬RealizePattern H1 H0 P E_U S) :=
          bernoulliProb_exists_le Ef hp0 hp1 ValidW _
      _ ≤ ∑ w ∈ ValidW, bernoulliProb Ef p (IsMin w) * B := Finset.sum_le_sum hper_w
      _ = (∑ w ∈ ValidW, bernoulliProb Ef p (IsMin w)) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hsum_le1 hB0
      _ = B := one_mul B
  · -- Empty embedding type: goodBlocks S = ∅, so m ≤ 0 contradicts hm_pos
    have hfalse : bernoulliProb Ef p
        (fun S => m ≤ (goodBlocks S).card ∧ ¬RealizePattern H1 H0 P E_U S) =
        bernoulliProb Ef p (fun _ => False) := by
      refine bernoulliProb_congr Ef p fun S _ => ⟨fun ⟨hm, _⟩ => ?_, False.elim⟩
      have hemp : goodBlocks S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr => by
        rcases (mem_posBlocks H1 H0 P R S r).mp hr with ⟨φ, _, _⟩
        exact hNonemptyEmb ⟨φ⟩
      rw [hemp] at hm; simp at hm; omega
    rw [hfalse, bernoulliProb_false]; exact hB0

/-
### Module 3E Part 2: Step 3 (AllDirty Bound via Sunflower + BK + Harris) and prob_realizePattern_fail_le
-/

/-- Generic counting bound for rooted embeddings fixing roots and mapping T ⊆ Fin v into Vfix. -/
private lemma card_rooted_ext_fixing_le {r v n : ℕ}
    (roots : Fin r → Fin n) (T : Finset (Fin v)) (Vfix : Finset (Fin n))
    (S : Finset (Fin r ⊕ Fin v ↪ Fin n))
    (hS : ∀ f ∈ S, (∀ i, f (.inl i) = roots i) ∧ (∀ u ∈ T, f (.inr u) ∈ Vfix)) :
    S.card ≤ Vfix.card ^ T.card * n ^ (v - T.card) := by
  let Tc := (Finset.univ : Finset (Fin v)) \ T
  have hTc : Tc.card = v - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hcard_prod :
      Fintype.card (({u : Fin v // u ∈ T} → {w : Fin n // w ∈ Vfix}) × ({u : Fin v // u ∈ Tc} → Fin n)) =
        Vfix.card ^ T.card * n ^ (v - T.card) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
        Fintype.card_coe, Fintype.card_fin, hTc]
  rw [← hcard_prod, ← Finset.card_univ, ← Finset.card_attach (s := S)]
  refine Finset.card_le_card_of_injOn
    (fun f => (fun u : {u : Fin v // u ∈ T} => ⟨f.val (.inr u.val), (hS f.val f.property).2 u.val u.property⟩,
               fun u : {u : Fin v // u ∈ Tc} => f.val (.inr u.val)))
    (fun _ _ => Finset.mem_univ _) ?_
  intro f1 _ f2 _ heq
  have hp := Prod.mk.inj heq
  apply Subtype.ext; apply Function.Embedding.ext; intro z
  cases z with
  | inl i => exact ((hS f1.val f1.property).1 i).trans ((hS f2.val f2.property).1 i).symm
  | inr u =>
    by_cases hu : u ∈ T
    · exact congrArg Subtype.val (congrFun hp.1 ⟨u, hu⟩)
    · exact congrFun hp.2 ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩

/-- Number of edges of rootedCopyEdges H f with at least one endpoint outside Vfix
is at least H.edgeCount - H.subEdgeCount T, where T = {u | f (.inr u) ∈ Vfix}. -/
private lemma edgeSet_outside_Vfix_card_ge {r v n : ℕ}
    (H : RootedGraph r v) (f : Fin r ⊕ Fin v ↪ Fin n)
    (Vfix : Finset (Fin n)) :
    let T := Finset.univ.filter fun u : Fin v => f (.inr u) ∈ Vfix
    H.edgeCount - H.subEdgeCount T ≤
      ((rootedCopyEdges H f).filter fun ed => ∃ w ∈ ed, w ∉ Vfix).card := by
  classical
  intro T
  let Ein := H.graph.edgeFinset.filter fun e =>
    ∀ x ∈ e, match x with | .inl _ => True | .inr u => u ∈ T
  let EoutH := H.graph.edgeFinset \ Ein
  have hEin_eq : Ein.card = H.subEdgeCount T := by
    unfold RootedGraph.subEdgeCount; congr 1; ext e; simp [Ein]
  have hEoutH_card : EoutH.card = H.edgeCount - H.subEdgeCount T := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hEin_eq]
    rfl
  rw [← hEoutH_card]
  refine Finset.card_le_card_of_injOn (Sym2.map f) (fun e he => ?_) ?_
  · rcases Finset.mem_sdiff.mp he with ⟨heH, hnot_in⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heH, rfl⟩, ?_⟩
    have hnot_all : ¬∀ x ∈ e, match x with | .inl _ => True | .inr u => u ∈ T :=
      fun h => hnot_in (Finset.mem_filter.mpr ⟨heH, h⟩)
    push Not at hnot_all
    rcases hnot_all with ⟨x, hxe, hxbad⟩
    cases x with
    | inl i => simp at hxbad
    | inr u =>
      refine ⟨f (.inr u), Sym2.mem_map.mpr ⟨.inr u, hxe, rfl⟩, fun hmem => ?_⟩
      exact hxbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
  · intro e1 _ e2 _ hmap
    exact Sym2.map.injective f.injective hmap

/-- Number of k-element subsets of s is at most s.card ^ k. -/
private lemma card_powersetCard_le_pow {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) :
    (s.powersetCard k).card ≤ s.card ^ k := by
  have hdesc : ∀ m t : ℕ, m.descFactorial t ≤ m ^ t := by
    intro m t; induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le m t) ih
  rw [Finset.card_powersetCard, Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (hdesc s.card k)

/-- Vertices incident to a set of edges C. -/
private def edgeVerts {n : ℕ} (C : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun w : Fin n => ∃ ed ∈ C, w ∈ ed

private lemma mem_edgeVerts {n : ℕ} {C : Finset (Sym2 (Fin n))} {w : Fin n} :
    w ∈ edgeVerts C ↔ ∃ ed ∈ C, w ∈ ed := by
  simp [edgeVerts]

private lemma card_edgeVerts_le {n : ℕ} (C : Finset (Sym2 (Fin n))) :
    (edgeVerts C).card ≤ 2 * C.card := by
  have hcov : edgeVerts C ⊆ C.biUnion fun ed => Finset.univ.filter fun w : Fin n => w ∈ ed := by
    intro w hw; rcases mem_edgeVerts.mp hw with ⟨ed, hed, hwe⟩
    exact Finset.mem_biUnion.mpr ⟨ed, hed, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwe⟩⟩
  have htwo : ∀ ed : Sym2 (Fin n), (Finset.univ.filter fun w : Fin n => w ∈ ed).card ≤ 2 := by
    intro ed; induction ed using Sym2.ind with
    | _ u v =>
      have hsub : Finset.univ.filter (fun w : Fin n => w ∈ s(u, v)) ⊆ {u, v} := by
        intro w hw
        rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hw).2 with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  calc (edgeVerts C).card
      ≤ (C.biUnion fun ed => Finset.univ.filter fun w : Fin n => w ∈ ed).card := Finset.card_le_card hcov
    _ ≤ ∑ ed ∈ C, (Finset.univ.filter fun w : Fin n => w ∈ ed).card := Finset.card_biUnion_le
    _ ≤ ∑ _ed ∈ C, 2 := Finset.sum_le_sum fun ed _ => htwo ed
    _ = 2 * C.card := by simp [mul_comm]

/-- Fixed minimal-witness configuration for Step 3. -/
private structure WitnessCfg {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) (E_U : Finset (Sym2 (Fin n))) (m : ℕ) where
  Im : Finset (Fin (2 * m))
  hIm_card : Im.card = m
  φ : Fin (2 * m) → OmegaV H1 H0 P ↪ Fin n
  hφB : ∀ r ∈ Im, ∀ z, φ r z ∈ vertexBlock P.U (2 * m) r

private noncomputable def WitnessCfg.M {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m) :
    Finset (Sym2 (Fin n)) :=
  cfg.Im.biUnion fun r =>
    if hr : r ∈ cfg.Im then
      omegaEdges H1 H0 P (cfg.φ r) (fun z => vertexBlock_not_in_U P.U (2 * m) r (cfg.hφB r hr z))
    else ∅

private noncomputable def WitnessCfg.Erem {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m) :
    Finset (Sym2 (Fin n)) :=
  freeEdges n P.U \ cfg.M

private noncomputable def WitnessCfg.Vbase {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m) :
    Finset (Fin n) :=
  P.U ∪ cfg.Im.biUnion fun r => Finset.univ.image (fun z => cfg.φ r z)

private noncomputable def WitnessCfg.Vrem {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m) :
    Finset (Fin n) :=
  Finset.univ \ cfg.Vbase

private lemma WitnessCfg.M_endpoints_in_Vbase {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    {ed : Sym2 (Fin n)} (hed : ed ∈ cfg.M) {w : Fin n} (hw : w ∈ ed) : w ∈ cfg.Vbase := by
  rcases Finset.mem_biUnion.mp hed with ⟨r, hr, hed_r⟩
  rw [dif_pos hr] at hed_r
  rcases omegaEdges_mem_range_or_U H1 H0 P (cfg.φ r) _ hed_r hw with hrg | hU
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hrg⟩)
  · exact Finset.mem_union_left _ hU

private lemma WitnessCfg.Vbase_card_le {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m) :
    cfg.Vbase.card ≤ P.U.card + m * Fintype.card (OmegaV H1 H0 P) := by
  have hbi : (cfg.Im.biUnion fun r => Finset.univ.image (fun z => cfg.φ r z)).card ≤
      m * Fintype.card (OmegaV H1 H0 P) := by
    calc (cfg.Im.biUnion _).card
        ≤ ∑ r ∈ cfg.Im, (Finset.univ.image (fun z => cfg.φ r z)).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ cfg.Im, Fintype.card (OmegaV H1 H0 P) := Finset.sum_le_sum fun r _ => by
          rw [Finset.card_image_of_injective _ (cfg.φ r).injective, Finset.card_univ]
      _ = m * Fintype.card (OmegaV H1 H0 P) := by rw [Finset.sum_const, cfg.hIm_card, smul_eq_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hbi _)

private lemma WitnessCfg.Vbase_pos {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (hm_pos : 1 ≤ m) : 1 ≤ cfg.Vbase.card := by
  have hne : cfg.Im.Nonempty := Finset.card_pos.mp (by rw [cfg.hIm_card]; omega)
  rcases hne with ⟨r, hr⟩
  have hz : OmegaV H1 H0 P := .inl ⟨0, by have := P.hroot_pos; omega⟩
  exact Finset.card_pos.mpr ⟨cfg.φ r hz, Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)⟩

private def WitnessCfg.IsForbH1 {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (r : Fin (2 * m)) (f : Fin 1 ⊕ Fin H1.v ↪ Fin n) : Prop :=
  ∃ x ∈ P.forbH1, f (.inl 0) = cfg.φ r (.inl x) ∧
    ∀ c : Fin P.numChild, P.parent c = x → f (.inr H1.special) ≠ cfg.φ r (.inl (P.childIdx c))

private def WitnessCfg.IsForbH0 {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (r : Fin (2 * m)) (f : Fin 2 ⊕ Fin H0.v ↪ Fin n) : Prop :=
  ∃ e0 ∈ P.forbH0,
    (f (.inl 0) = cfg.φ r (.inl e0.1) ∧ f (.inl 1) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)) ∨
    (f (.inl 1) = cfg.φ r (.inl e0.1) ∧ f (.inl 0) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u))

private def WitnessCfg.IsForbCopy {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (r : Fin (2 * m)) (F : Finset (Sym2 (Fin n))) (V_int : Finset (Fin n)) : Prop :=
  (∃ f : Fin 1 ⊕ Fin H1.v ↪ Fin n, cfg.IsForbH1 r f ∧
    F = rootedCopyEdges H1.rooted f ∧ V_int = Finset.univ.image (fun u => f (.inr u))) ∨
  (∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n, cfg.IsForbH0 r f ∧
    F = rootedCopyEdges H0.rooted f ∧ V_int = Finset.univ.image (fun u => f (.inr u)))

/-- Every forbidden copy in E_U ∪ M ∪ S' (with S' ⊆ Erem) at block r ∈ Im must contain
an edge of F ∩ S' incident to vertexBlock r. -/
private lemma WitnessCfg.forb_hits_Erem {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    (hIso : GraphIso H1 H0)
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    {r : Fin (2 * m)} (hr : r ∈ cfg.Im)
    {S' : Finset (Sym2 (Fin n))}
    {F : Finset (Sym2 (Fin n))} {V_int : Finset (Fin n)}
    (hF : cfg.IsForbCopy r F V_int) (hF_sub : F ⊆ E_U ∪ cfg.M ∪ S') :
    ∃ ed ∈ F ∩ S', ∃ w ∈ ed, w ∈ vertexBlock P.U (2 * m) r := by
  let hdisjU : ∀ z, cfg.φ r z ∉ P.U := fun z => vertexBlock_not_in_U P.U (2 * m) r (cfg.hφB r hr z)
  let Mr := E_U ∪ omegaEdges H1 H0 P (cfg.φ r) hdisjU
  have hMr_eq : Mr = E_U ∪ omegaEdges H1 H0 P (cfg.φ r) hdisjU := rfl
  have hsub_Mr : F ⊆ Mr ∪ ((cfg.M \ omegaEdges H1 H0 P (cfg.φ r) hdisjU) ∪ S') := by
    intro ed hed
    rcases Finset.mem_union.mp (hF_sub hed) with hUM | hS
    · rcases Finset.mem_union.mp hUM with hU | hM
      · exact Finset.mem_union_left _ (hMr_eq ▸ Finset.mem_union_left _ hU)
      · by_cases hOm : ed ∈ omegaEdges H1 H0 P (cfg.φ r) hdisjU
        · exact Finset.mem_union_left _ (hMr_eq ▸ Finset.mem_union_right _ hOm)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hM, hOm⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hS)
  have hforb_spec :
      (∃ x ∈ P.forbH1, ∃ f : Fin 1 ⊕ Fin H1.v ↪ Fin n,
        F = rootedCopyEdges H1.rooted f ∧ f (.inl 0) = cfg.φ r (.inl x) ∧
        ∀ c : Fin P.numChild, P.parent c = x → f (.inr H1.special) ≠ cfg.φ r (.inl (P.childIdx c))) ∨
      (∃ e0 ∈ P.forbH0, ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
        F = rootedCopyEdges H0.rooted f ∧
        ((f (.inl 0) = cfg.φ r (.inl e0.1) ∧ f (.inl 1) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)) ∨
         (f (.inl 1) = cfg.φ r (.inl e0.1) ∧ f (.inl 0) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)))) := by
    rcases hF with ⟨f, ⟨x, hx, h0, hnc⟩, rfl, _⟩ | ⟨f, ⟨e0, he0, hrt⟩, rfl, _⟩
    · exact Or.inl ⟨x, hx, f, rfl, h0, hnc⟩
    · exact Or.inr ⟨e0, he0, f, rfl, hrt⟩
  rcases forb_copy_hits_block_edge H1 H0 hIso P E_U hEU_in_U (cfg.φ r) hdisjU
      ((cfg.M \ omegaEdges H1 H0 P (cfg.φ r) hdisjU) ∪ S') F hsub_Mr hforb_spec with
    ⟨ed, hedF, hed_diff, w, hwe, ⟨z, rfl⟩⟩
  have hwr : cfg.φ r z ∈ vertexBlock P.U (2 * m) r := cfg.hφB r hr z
  have hed_in : ed ∈ (cfg.M \ omegaEdges H1 H0 P (cfg.φ r) hdisjU) ∪ S' := (Finset.mem_sdiff.mp hed_diff).1
  rcases Finset.mem_union.mp hed_in with hMdiff | hS
  · exfalso
    rcases Finset.mem_sdiff.mp hMdiff with ⟨hedM, hnotOm⟩
    rcases Finset.mem_biUnion.mp hedM with ⟨r', hr', hed_r'⟩
    rw [dif_pos hr'] at hed_r'
    by_cases heq : r' = r
    · subst heq; exact hnotOm hed_r'
    · have hed_blk := omegaEdges_subset_edgeBlock H1 H0 P (2 * m) r' (cfg.φ r') (cfg.hφB r' hr') hed_r'
      rcases (Finset.mem_filter.mp hed_blk).2.2 (cfg.φ r z) hwe with hBr' | hU
      · exact Finset.disjoint_left.mp (vertexBlock_disjoint P.U (2 * m) heq) hBr' hwr
      · exact hdisjU z hU
  · exact ⟨ed, Finset.mem_inter.mpr ⟨hedF, hS⟩, cfg.φ r z, hwe, hwr⟩

/-- Extracting a forbidden copy from a dirty block r ∈ Im. -/
private lemma WitnessCfg.forb_of_dirty {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    {S' : Finset (Sym2 (Fin n))} {r : Fin (2 * m)}
    (hdirty : ¬(ForbH1At H1 H0 P (mkGraph (E_U ∪ (cfg.M ∪ S'))) (cfg.φ r) ∧
                ForbH0At H1 H0 P (mkGraph (E_U ∪ (cfg.M ∪ S'))) (cfg.φ r))) :
    ∃ F V_int, cfg.IsForbCopy r F V_int ∧ F ⊆ E_U ∪ cfg.M ∪ S' := by
  have hunion_eq : E_U ∪ (cfg.M ∪ S') = E_U ∪ cfg.M ∪ S' := (Finset.union_assoc _ _ _).symm
  rw [hunion_eq] at hdirty
  by_cases h1 : ForbH1At H1 H0 P (mkGraph (E_U ∪ cfg.M ∪ S')) (cfg.φ r)
  · have h2 : ¬ForbH0At H1 H0 P (mkGraph (E_U ∪ cfg.M ∪ S')) (cfg.φ r) := fun h => hdirty ⟨h1, h⟩
    unfold ForbH0At at h2; push Not at h2
    rcases h2 with ⟨e0, he0, f, hcopy, hrt⟩
    refine ⟨rootedCopyEdges H0.rooted f, Finset.univ.image (fun u => f (.inr u)),
      Or.inr ⟨f, ⟨e0, he0, hrt⟩, rfl, rfl⟩, ?_⟩
    intro ed hed
    rcases Finset.mem_image.mp hed with ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ z1 z2 =>
      exact (mkGraph_adj _ _ _).mp (hcopy z1 z2 (H0.rooted.graph.mem_edgeFinset.mp he)) |>.1
  · unfold ForbH1At at h1; push Not at h1
    rcases h1 with ⟨x, hx, f, hcopy, h0, hnc⟩
    refine ⟨rootedCopyEdges H1.rooted f, Finset.univ.image (fun u => f (.inr u)),
      Or.inl ⟨f, ⟨x, hx, h0, hnc⟩, rfl, rfl⟩, ?_⟩
    intro ed hed
    rcases Finset.mem_image.mp hed with ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ z1 z2 =>
      exact (mkGraph_adj _ _ _).mp (hcopy z1 z2 (H1.rooted.graph.mem_edgeFinset.mp he)) |>.1

/-- Tainted-or-hitting-Vfix forbidden copy event at block r modulo C (on S' ⊆ cfg.Erem \ C). -/
private def WitnessCfg.TaintAt {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (Vfix : Finset (Fin n)) (C : Finset (Sym2 (Fin n))) (r : Fin (2 * m))
    (S' : Finset (Sym2 (Fin n))) : Prop :=
  ∃ F V_int, cfg.IsForbCopy r F V_int ∧ F ⊆ E_U ∪ cfg.M ∪ C ∪ S' ∧ (∃ w ∈ V_int, w ∈ Vfix)

private lemma WitnessCfg.taintAt_increasing {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (Vfix : Finset (Fin n)) (C : Finset (Sym2 (Fin n))) (r : Fin (2 * m)) :
    IsIncreasing (cfg.TaintAt Vfix C r) := by
  rintro S1 S2 h12 ⟨F, V_int, hF, hsub, hhit⟩
  exact ⟨F, V_int, hF, hsub.trans (Finset.union_subset_union_right h12), hhit⟩

private lemma RootedGraph.subEdgeCount_le_edgeCount {r v : ℕ} (H : RootedGraph r v) (T : Finset (Fin v)) :
    H.subEdgeCount T ≤ H.edgeCount := by
  unfold RootedGraph.subEdgeCount RootedGraph.edgeCount
  letI := Classical.decPred (fun e : Sym2 (Fin r ⊕ Fin v) =>
    ∀ x ∈ e, match x with | .inl _ => True | .inr u => u ∈ T)
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Helper: bound for a single rooted strictly balanced graph H with fixed roots in Vfix
having at least one interior vertex in Vfix and at least one edge in Eavail. -/
private lemma prob_single_rooted_taint_le {a b r v n : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n)
    (H : RootedGraph r v)
    (hbal_eq : b * v = a * H.edgeCount)
    (hstrict : ∀ T : Finset (Fin v), T.Nonempty → T ≠ Finset.univ →
      (T.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (H.subEdgeCount T : ℝ) ≥ 1 / (b : ℝ))
    (Eavail Efixed : Finset (Sym2 (Fin n))) (hdisj : Disjoint Eavail Efixed)
    (Vfix : Finset (Fin n)) (hVfix_pos : 1 ≤ Vfix.card)
    (hEfixed_in : ∀ ed ∈ Efixed, ∀ w ∈ ed, w ∈ Vfix)
    (hEavail_all : ∀ ed ∈ offDiagPairs n, (∃ w ∈ ed, w ∉ Vfix) → ed ∈ Eavail)
    (roots : Fin r → Fin n)
    (Ev : Finset (Sym2 (Fin n)) → Prop)
    (hEv : ∀ S' ⊆ Eavail, Ev S' → ∃ f : Fin r ⊕ Fin v ↪ Fin n,
      (∀ i, f (.inl i) = roots i) ∧
      (∃ u : Fin v, f (.inr u) ∈ Vfix) ∧
      rootedCopyEdges H f ⊆ Efixed ∪ S' ∧
      ((rootedCopyEdges H f) ∩ Eavail).Nonempty) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    bernoulliProb Eavail p Ev ≤ (2 * (Vfix.card : ℝ)) ^ v * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
  classical
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn
  let Tne : Finset (Finset (Fin v)) := Finset.univ.powerset.filter Finset.Nonempty
  have hcov_T : ∀ S' ⊆ Eavail, Ev S' →
      ∃ T ∈ Tne, ∃ f : Fin r ⊕ Fin v ↪ Fin n,
        (∀ i, f (.inl i) = roots i) ∧
        (Finset.univ.filter fun u : Fin v => f (.inr u) ∈ Vfix) = T ∧
        ((rootedCopyEdges H f) ∩ Eavail) ⊆ S' ∧
        ((rootedCopyEdges H f) ∩ Eavail).Nonempty := by
    intro S' hS' hE
    rcases hEv S' hS' hE with ⟨f, hrt, ⟨u0, hu0⟩, hsub, hne⟩
    let T := Finset.univ.filter fun u : Fin v => f (.inr u) ∈ Vfix
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩⟩⟩, f, hrt, rfl, ?_, hne⟩
    intro ed hed
    rcases Finset.mem_inter.mp hed with ⟨hedF, hedA⟩
    rcases Finset.mem_union.mp (hsub hedF) with hFx | hS
    · exact (Finset.disjoint_left.mp hdisj hedA hFx).elim
    · exact hS
  have hT_bound : ∀ T ∈ Tne,
      bernoulliProb Eavail p (fun S' => ∃ f : Fin r ⊕ Fin v ↪ Fin n,
        (∀ i, f (.inl i) = roots i) ∧
        (Finset.univ.filter fun u : Fin v => f (.inr u) ∈ Vfix) = T ∧
        ((rootedCopyEdges H f) ∩ Eavail) ⊆ S' ∧
        ((rootedCopyEdges H f) ∩ Eavail).Nonempty) ≤
      (Vfix.card : ℝ) ^ v * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
    intro T hT
    have hTne : T.Nonempty := (Finset.mem_filter.mp hT).2
    let FT : Finset (Fin r ⊕ Fin v ↪ Fin n) := Finset.univ.filter fun f =>
      (∀ i, f (.inl i) = roots i) ∧
      (Finset.univ.filter fun u : Fin v => f (.inr u) ∈ Vfix) = T ∧
      ((rootedCopyEdges H f) ∩ Eavail).Nonempty
    have hFT_card : FT.card ≤ Vfix.card ^ T.card * n ^ (v - T.card) :=
      card_rooted_ext_fixing_le roots T Vfix FT fun f hf => by
        have hm := (Finset.mem_filter.mp hf).2
        refine ⟨hm.1, fun u hu => ?_⟩
        rw [← hm.2.1] at hu; exact (Finset.mem_filter.mp hu).2
    have hT_le_v : T.card ≤ v := by
      calc T.card ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = v := Fintype.card_fin v
    have hper_f : ∀ f ∈ FT,
        bernoulliProb Eavail p (fun S' => ((rootedCopyEdges H f) ∩ Eavail) ⊆ S') ≤
          if T = Finset.univ then (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))
          else p ^ (H.edgeCount - H.subEdgeCount T) := by
      intro f hf
      rw [bernoulliProb_subset_eq Eavail _ Finset.inter_subset_right p]
      have hne_f : ((rootedCopyEdges H f) ∩ Eavail).Nonempty := (Finset.mem_filter.mp hf).2.2.2
      have hTeq : (Finset.univ.filter fun u : Fin v => f (.inr u) ∈ Vfix) = T := (Finset.mem_filter.mp hf).2.2.1
      split_ifs with hTu
      · have h1 : 1 ≤ ((rootedCopyEdges H f) ∩ Eavail).card := Finset.card_pos.mpr hne_f
        calc p ^ ((rootedCopyEdges H f) ∩ Eavail).card
            ≤ p ^ 1 := pow_le_pow_of_le_one hp0 hp1 h1
          _ = (n : ℝ) ^ (-(a : ℝ) / (b : ℝ)) := pow_one p
          _ ≤ (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
              have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_right ha1 hb_pos.le
      · have hout_sub : ((rootedCopyEdges H f).filter fun ed => ∃ w ∈ ed, w ∉ Vfix) ⊆
            (rootedCopyEdges H f) ∩ Eavail := by
          intro ed hed
          rcases Finset.mem_filter.mp hed with ⟨hedF, hex⟩
          refine Finset.mem_inter.mpr ⟨hedF, hEavail_all ed ?_ hex⟩
          rcases Finset.mem_image.mp hedF with ⟨e, he, rfl⟩
          induction e using Sym2.ind with
          | _ z1 z2 =>
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [Sym2.map_mk, Sym2.isDiag_iff_proj_eq]
            intro h; exact H.graph.ne_of_adj (H.graph.mem_edgeFinset.mp he) (f.injective h)
        have hge := (edgeSet_outside_Vfix_card_ge H f Vfix).trans (Finset.card_le_card hout_sub)
        rw [hTeq] at hge
        exact pow_le_pow_of_le_one hp0 hp1 hge
    have hprob_le : bernoulliProb Eavail p (fun S' => ∃ f : Fin r ⊕ Fin v ↪ Fin n,
          (∀ i, f (.inl i) = roots i) ∧
          (Finset.univ.filter fun u : Fin v => f (.inr u) ∈ Vfix) = T ∧
          ((rootedCopyEdges H f) ∩ Eavail) ⊆ S' ∧
          ((rootedCopyEdges H f) ∩ Eavail).Nonempty) ≤
        (FT.card : ℝ) * (if T = Finset.univ then (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))
          else p ^ (H.edgeCount - H.subEdgeCount T)) := by
      calc bernoulliProb Eavail p _
          ≤ bernoulliProb Eavail p (fun S' => ∃ f ∈ FT, ((rootedCopyEdges H f) ∩ Eavail) ⊆ S') :=
            bernoulliProb_mono Eavail hp0 hp1 fun S' _ ⟨f, hrt, hTeq, hsub, hne⟩ =>
              ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt, hTeq, hne⟩, hsub⟩
        _ ≤ ∑ f ∈ FT, bernoulliProb Eavail p (fun S' => ((rootedCopyEdges H f) ∩ Eavail) ⊆ S') :=
            bernoulliProb_exists_le Eavail hp0 hp1 FT _
        _ ≤ ∑ _f ∈ FT, (if T = Finset.univ then (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))
              else p ^ (H.edgeCount - H.subEdgeCount T)) := Finset.sum_le_sum hper_f
        _ = (FT.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hVpow : (Vfix.card : ℝ) ^ T.card ≤ (Vfix.card : ℝ) ^ v :=
      pow_le_pow_right₀ (by exact_mod_cast hVfix_pos) hT_le_v
    refine le_trans hprob_le ?_
    split_ifs with hTu
    · have hTc : T.card = v := by rw [hTu, Finset.card_univ, Fintype.card_fin]
      have hFT_r : (FT.card : ℝ) ≤ (Vfix.card : ℝ) ^ v := by
        rw [hTc, Nat.sub_self, pow_zero, mul_one] at hFT_card
        exact_mod_cast hFT_card
      exact mul_le_mul_of_nonneg_right hFT_r (Real.rpow_nonneg hn_pos.le _)
    · have hFT_r : (FT.card : ℝ) ≤ (Vfix.card : ℝ) ^ v * (n : ℝ) ^ (v - T.card) := by
        calc (FT.card : ℝ) ≤ (Vfix.card : ℝ) ^ T.card * (n : ℝ) ^ (v - T.card) := by exact_mod_cast hFT_card
          _ ≤ (Vfix.card : ℝ) ^ v * (n : ℝ) ^ (v - T.card) := mul_le_mul_of_nonneg_right hVpow (by positivity)
      have hsub_le_ec : H.subEdgeCount T ≤ H.edgeCount := H.subEdgeCount_le_edgeCount T
      have hbal_r : (v : ℝ) = ((a : ℝ) / (b : ℝ)) * (H.edgeCount : ℝ) := by
        have h1 : (b : ℝ) * (v : ℝ) = (a : ℝ) * (H.edgeCount : ℝ) := by exact_mod_cast hbal_eq
        rw [div_mul_eq_mul_div, eq_div_iff hb_pos.ne']; linarith
      have hexp_le : (n : ℝ) ^ (v - T.card) * p ^ (H.edgeCount - H.subEdgeCount T) ≤
          (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
        dsimp only [p]
        rw [← Real.rpow_natCast (n : ℝ) (v - T.card), ← Real.rpow_natCast _ (H.edgeCount - H.subEdgeCount T),
            ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
        rw [Nat.cast_sub hT_le_v, Nat.cast_sub hsub_le_ec]
        have hst := hstrict T hTne hTu
        have heq_e : ((v : ℝ) - (T.card : ℝ)) + (-(a : ℝ) / (b : ℝ)) * ((H.edgeCount : ℝ) - (H.subEdgeCount T : ℝ)) =
            -((T.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (H.subEdgeCount T : ℝ)) := by
          rw [hbal_r]; ring
        rw [heq_e, neg_div]; linarith
      calc (FT.card : ℝ) * p ^ (H.edgeCount - H.subEdgeCount T)
          ≤ ((Vfix.card : ℝ) ^ v * (n : ℝ) ^ (v - T.card)) * p ^ (H.edgeCount - H.subEdgeCount T) :=
            mul_le_mul_of_nonneg_right hFT_r (pow_nonneg hp0 _)
        _ = (Vfix.card : ℝ) ^ v * ((n : ℝ) ^ (v - T.card) * p ^ (H.edgeCount - H.subEdgeCount T)) := by ring
        _ ≤ (Vfix.card : ℝ) ^ v * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hTne_card : (Tne.card : ℝ) ≤ (2 : ℝ) ^ v := by
    have h1 : Tne.card ≤ 2 ^ v := by
      calc Tne.card ≤ (Finset.univ : Finset (Fin v)).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ v := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast h1
  calc bernoulliProb Eavail p Ev
      ≤ bernoulliProb Eavail p (fun S' => ∃ T ∈ Tne, ∃ f : Fin r ⊕ Fin v ↪ Fin n,
          (∀ i, f (.inl i) = roots i) ∧
          (Finset.univ.filter fun u : Fin v => f (.inr u) ∈ Vfix) = T ∧
          ((rootedCopyEdges H f) ∩ Eavail) ⊆ S' ∧
          ((rootedCopyEdges H f) ∩ Eavail).Nonempty) := bernoulliProb_mono Eavail hp0 hp1 hcov_T
    _ ≤ ∑ T ∈ Tne, bernoulliProb Eavail p (fun S' => ∃ f : Fin r ⊕ Fin v ↪ Fin n,
          (∀ i, f (.inl i) = roots i) ∧
          (Finset.univ.filter fun u : Fin v => f (.inr u) ∈ Vfix) = T ∧
          ((rootedCopyEdges H f) ∩ Eavail) ⊆ S' ∧
          ((rootedCopyEdges H f) ∩ Eavail).Nonempty) := bernoulliProb_exists_le Eavail hp0 hp1 Tne _
    _ ≤ ∑ _T ∈ Tne, ((Vfix.card : ℝ) ^ v * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := Finset.sum_le_sum hT_bound
    _ = (Tne.card : ℝ) * ((Vfix.card : ℝ) ^ v * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ v * ((Vfix.card : ℝ) ^ v * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) :=
        mul_le_mul_of_nonneg_right hTne_card (by positivity)
    _ = (2 * (Vfix.card : ℝ)) ^ v * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by rw [mul_pow]; ring

/-- Lemma 1: single-block tainted probability bound (covers both BadTaintDisj and BadCore). -/
private lemma prob_taint_single_le {a b n m : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n) (hm_pos : 1 ≤ m)
    {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v} (hIso : GraphIso H1 H0) {P : TreePattern a n}
    {E_U : Finset (Sym2 (Fin n))} (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (cfg : WitnessCfg H1 H0 P E_U m)
    (Vfix : Finset (Fin n)) (hVbase_sub : cfg.Vbase ⊆ Vfix)
    (C : Finset (Sym2 (Fin n))) (hC_sub : C ⊆ cfg.Erem)
    (hC_in : ∀ ed ∈ C, ∀ w ∈ ed, w ∈ Vfix)
    {r : Fin (2 * m)} (hr : r ∈ cfg.Im)
    (hC_disj_r : ∀ ed ∈ C, ∀ w ∈ ed, w ∉ vertexBlock P.U (2 * m) r) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    let mu_pat : ℝ := ((P.forbH1.card + 2 * P.forbH0.card : ℕ) : ℝ)
    let v_max : ℕ := max H1.v H0.v
    bernoulliProb (cfg.Erem \ C) p (cfg.TaintAt Vfix C r) ≤
      mu_pat * (2 * (Vfix.card : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
  classical
  intro p mu_pat v_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn
  have hVfix_pos : 1 ≤ Vfix.card := (cfg.Vbase_pos hm_pos).trans (Finset.card_le_card hVbase_sub)
  let Eavail := cfg.Erem \ C
  let Efixed := E_U ∪ cfg.M ∪ C
  have hdisj : Disjoint Eavail Efixed := by
    refine Finset.disjoint_left.mpr fun ed h1 h2 => ?_
    rcases Finset.mem_sdiff.mp h1 with ⟨hedR, hnotC⟩
    rcases Finset.mem_sdiff.mp hedR with ⟨hedF, hnotM⟩
    rcases Finset.mem_union.mp h2 with hUM | hC
    · rcases Finset.mem_union.mp hUM with hU | hM
      · exact (Finset.mem_filter.mp hedF).2 (hEU_in_U ed hU)
      · exact hnotM hM
    · exact hnotC hC
  have hEfixed_in : ∀ ed ∈ Efixed, ∀ w ∈ ed, w ∈ Vfix := fun ed hed w hw => by
    rcases Finset.mem_union.mp hed with hUM | hC
    · rcases Finset.mem_union.mp hUM with hU | hM
      · exact hVbase_sub (Finset.mem_union_left _ (hEU_in_U ed hU w hw))
      · exact hVbase_sub (cfg.M_endpoints_in_Vbase hM hw)
    · exact hC_in ed hC w hw
  have hEavail_all : ∀ ed ∈ offDiagPairs n, (∃ w ∈ ed, w ∉ Vfix) → ed ∈ Eavail := fun ed hoff ⟨w, hwe, hw_out⟩ => by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hoff, fun hall =>
      hw_out (hVbase_sub (Finset.mem_union_left _ (hall w hwe)))⟩, fun hM =>
      hw_out (hVbase_sub (cfg.M_endpoints_in_Vbase hM hwe))⟩, fun hC => hw_out (hC_in ed hC w hwe)⟩
  have h2V_ge1 : (1 : ℝ) ≤ 2 * (Vfix.card : ℝ) := by
    have : (1 : ℝ) ≤ (Vfix.card : ℝ) := by exact_mod_cast hVfix_pos
    linarith
  have h1_bound : ∀ x ∈ P.forbH1,
      bernoulliProb Eavail p (fun S' => ∃ f : Fin 1 ⊕ Fin H1.v ↪ Fin n,
        f (.inl 0) = cfg.φ r (.inl x) ∧
        (∀ c : Fin P.numChild, P.parent c = x → f (.inr H1.special) ≠ cfg.φ r (.inl (P.childIdx c))) ∧
        rootedCopyEdges H1.rooted f ⊆ Efixed ∪ S' ∧ ∃ u : Fin H1.v, f (.inr u) ∈ Vfix) ≤
      (2 * (Vfix.card : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
    intro x hx
    let Ev1 : Finset (Sym2 (Fin n)) → Prop := fun S' => ∃ f : Fin 1 ⊕ Fin H1.v ↪ Fin n,
      f (.inl 0) = cfg.φ r (.inl x) ∧
      (∀ c : Fin P.numChild, P.parent c = x → f (.inr H1.special) ≠ cfg.φ r (.inl (P.childIdx c))) ∧
      rootedCopyEdges H1.rooted f ⊆ Efixed ∪ S' ∧ ∃ u : Fin H1.v, f (.inr u) ∈ Vfix
    have hle := prob_single_rooted_taint_le ha hab hn H1.rooted H1.balanced_eq H1.strict_balance
      Eavail Efixed hdisj Vfix hVfix_pos hEfixed_in hEavail_all (fun _ => cfg.φ r (.inl x)) Ev1
      (fun S' hS' ⟨f, h0, hnc, hsub, hu⟩ => by
        have hsub' : rootedCopyEdges H1.rooted f ⊆ E_U ∪ cfg.M ∪ (C ∪ S') := by
          intro ed hed; rcases Finset.mem_union.mp (hsub hed) with hFx | hS
          · rcases Finset.mem_union.mp hFx with hUM | hC
            · exact Finset.mem_union_left _ hUM
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ hC)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hS)
        rcases cfg.forb_hits_Erem hIso hEU_in_U hr (Or.inl ⟨f, ⟨x, hx, h0, hnc⟩, rfl, rfl⟩) hsub' with
          ⟨ed, hed_in, w, hwe, hwB⟩
        rcases Finset.mem_inter.mp hed_in with ⟨hedF, hedCS⟩
        have hedS' : ed ∈ S' := (Finset.mem_union.mp hedCS).resolve_left fun hC => hC_disj_r ed hC w hwe hwB
        exact ⟨f, fun i => by rw [Subsingleton.elim i 0]; exact h0, hu, hsub,
          ⟨ed, Finset.mem_inter.mpr ⟨hedF, hS' hedS'⟩⟩⟩)
    exact le_trans hle (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h2V_ge1 (le_max_left _ _)) (Real.rpow_nonneg hn_pos.le _))
  have h0_bound : ∀ e0 ∈ P.forbH0, ∀ dir : Bool,
      bernoulliProb Eavail p (fun S' => ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
        (if dir then
          f (.inl 0) = cfg.φ r (.inl e0.1) ∧ f (.inl 1) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)
        else
          f (.inl 1) = cfg.φ r (.inl e0.1) ∧ f (.inl 0) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)) ∧
        rootedCopyEdges H0.rooted f ⊆ Efixed ∪ S' ∧ ∃ u : Fin H0.v, f (.inr u) ∈ Vfix) ≤
      (2 * (Vfix.card : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
    intro e0 he0 dir
    let r0 := cfg.φ r (.inl e0.1)
    let r1 := match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u
    let roots : Fin 2 → Fin n := fun i => if dir then (if i = 0 then r0 else r1) else (if i = 0 then r1 else r0)
    let Ev0 : Finset (Sym2 (Fin n)) → Prop := fun S' => ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
      (if dir then
        f (.inl 0) = cfg.φ r (.inl e0.1) ∧ f (.inl 1) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)
      else
        f (.inl 1) = cfg.φ r (.inl e0.1) ∧ f (.inl 0) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)) ∧
      rootedCopyEdges H0.rooted f ⊆ Efixed ∪ S' ∧ ∃ u : Fin H0.v, f (.inr u) ∈ Vfix
    have hle := prob_single_rooted_taint_le ha hab hn H0.rooted H0.balanced_eq H0.strict_balance
      Eavail Efixed hdisj Vfix hVfix_pos hEfixed_in hEavail_all roots Ev0
      (fun S' hS' ⟨f, hrt, hsub, hu⟩ => by
        have hforb0 : cfg.IsForbH0 r f := by
          refine ⟨e0, he0, ?_⟩
          cases dir <;> simp at hrt ⊢
          · exact Or.inr hrt
          · exact Or.inl hrt
        have hsub' : rootedCopyEdges H0.rooted f ⊆ E_U ∪ cfg.M ∪ (C ∪ S') := by
          intro ed hed; rcases Finset.mem_union.mp (hsub hed) with hFx | hS
          · rcases Finset.mem_union.mp hFx with hUM | hC
            · exact Finset.mem_union_left _ hUM
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ hC)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hS)
        rcases cfg.forb_hits_Erem hIso hEU_in_U hr (Or.inr ⟨f, hforb0, rfl, rfl⟩) hsub' with
          ⟨ed, hed_in, w, hwe, hwB⟩
        rcases Finset.mem_inter.mp hed_in with ⟨hedF, hedCS⟩
        have hedS' : ed ∈ S' := (Finset.mem_union.mp hedCS).resolve_left fun hC => hC_disj_r ed hC w hwe hwB
        refine ⟨f, fun i => ?_, hu, hsub, ⟨ed, Finset.mem_inter.mpr ⟨hedF, hS' hedS'⟩⟩⟩
        fin_cases i <;> cases dir <;> simp [roots, r0, r1] at hrt ⊢ <;> tauto)
    exact le_trans hle (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h2V_ge1 (le_max_right _ _)) (Real.rpow_nonneg hn_pos.le _))
  -- Split TaintAt into H1-case or H0-dir-true or H0-dir-false
  have hsplit : bernoulliProb Eavail p (cfg.TaintAt Vfix C r) ≤
      bernoulliProb Eavail p (fun S' => ∃ x ∈ P.forbH1, ∃ f : Fin 1 ⊕ Fin H1.v ↪ Fin n,
        f (.inl 0) = cfg.φ r (.inl x) ∧
        (∀ c : Fin P.numChild, P.parent c = x → f (.inr H1.special) ≠ cfg.φ r (.inl (P.childIdx c))) ∧
        rootedCopyEdges H1.rooted f ⊆ Efixed ∪ S' ∧ ∃ u : Fin H1.v, f (.inr u) ∈ Vfix) +
      (bernoulliProb Eavail p (fun S' => ∃ e0 ∈ P.forbH0, ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
        (f (.inl 0) = cfg.φ r (.inl e0.1) ∧ f (.inl 1) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)) ∧
        rootedCopyEdges H0.rooted f ⊆ Efixed ∪ S' ∧ ∃ u : Fin H0.v, f (.inr u) ∈ Vfix) +
       bernoulliProb Eavail p (fun S' => ∃ e0 ∈ P.forbH0, ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
        (f (.inl 1) = cfg.φ r (.inl e0.1) ∧ f (.inl 0) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)) ∧
        rootedCopyEdges H0.rooted f ⊆ Efixed ∪ S' ∧ ∃ u : Fin H0.v, f (.inr u) ∈ Vfix)) := by
    refine le_trans (bernoulliProb_mono Eavail hp0 hp1 fun S' _ ⟨F, V_int, hF, hsub, w, hwV, hwF⟩ => ?_)
      (le_trans (bernoulliProb_or_le Eavail hp0 hp1 _ _)
        (add_le_add le_rfl (bernoulliProb_or_le Eavail hp0 hp1 _ _)))
    rcases hF with ⟨f, ⟨x, hx, h0, hnc⟩, rfl, rfl⟩ | ⟨f, ⟨e0, he0, hrt⟩, rfl, rfl⟩
    · rcases Finset.mem_image.mp hwV with ⟨u, _, rfl⟩
      exact Or.inl ⟨x, hx, f, h0, hnc, hsub, u, hwF⟩
    · rcases Finset.mem_image.mp hwV with ⟨u, _, rfl⟩
      rcases hrt with hrt1 | hrt2
      · exact Or.inr (Or.inl ⟨e0, he0, f, hrt1, hsub, u, hwF⟩)
      · exact Or.inr (Or.inr ⟨e0, he0, f, hrt2, hsub, u, hwF⟩)
  have hsum1 : bernoulliProb Eavail p (fun S' => ∃ x ∈ P.forbH1, ∃ f : Fin 1 ⊕ Fin H1.v ↪ Fin n,
        f (.inl 0) = cfg.φ r (.inl x) ∧
        (∀ c : Fin P.numChild, P.parent c = x → f (.inr H1.special) ≠ cfg.φ r (.inl (P.childIdx c))) ∧
        rootedCopyEdges H1.rooted f ⊆ Efixed ∪ S' ∧ ∃ u : Fin H1.v, f (.inr u) ∈ Vfix) ≤
      (P.forbH1.card : ℝ) * ((2 * (Vfix.card : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
    refine le_trans (bernoulliProb_exists_le Eavail hp0 hp1 P.forbH1 _) ?_
    calc ∑ x ∈ P.forbH1, _ ≤ ∑ _x ∈ P.forbH1, _ := Finset.sum_le_sum h1_bound
      _ = (P.forbH1.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum0t : bernoulliProb Eavail p (fun S' => ∃ e0 ∈ P.forbH0, ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
        (f (.inl 0) = cfg.φ r (.inl e0.1) ∧ f (.inl 1) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)) ∧
        rootedCopyEdges H0.rooted f ⊆ Efixed ∪ S' ∧ ∃ u : Fin H0.v, f (.inr u) ∈ Vfix) ≤
      (P.forbH0.card : ℝ) * ((2 * (Vfix.card : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
    refine le_trans (bernoulliProb_exists_le Eavail hp0 hp1 P.forbH0 _) ?_
    calc ∑ e0 ∈ P.forbH0, _ ≤ ∑ _e0 ∈ P.forbH0, _ := Finset.sum_le_sum fun e0 he0 => by
          simpa using h0_bound e0 he0 true
      _ = (P.forbH0.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum0f : bernoulliProb Eavail p (fun S' => ∃ e0 ∈ P.forbH0, ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
        (f (.inl 1) = cfg.φ r (.inl e0.1) ∧ f (.inl 0) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)) ∧
        rootedCopyEdges H0.rooted f ⊆ Efixed ∪ S' ∧ ∃ u : Fin H0.v, f (.inr u) ∈ Vfix) ≤
      (P.forbH0.card : ℝ) * ((2 * (Vfix.card : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
    refine le_trans (bernoulliProb_exists_le Eavail hp0 hp1 P.forbH0 _) ?_
    calc ∑ e0 ∈ P.forbH0, _ ≤ ∑ _e0 ∈ P.forbH0, _ := Finset.sum_le_sum fun e0 he0 => by
          simpa using h0_bound e0 he0 false
      _ = (P.forbH0.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmu_eq : mu_pat = (P.forbH1.card : ℝ) + (P.forbH0.card : ℝ) + (P.forbH0.card : ℝ) := by
    dsimp only [mu_pat]; push_cast; ring
  calc bernoulliProb Eavail p (cfg.TaintAt Vfix C r)
      ≤ _ := hsplit
    _ ≤ (P.forbH1.card : ℝ) * ((2 * (Vfix.card : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) +
        ((P.forbH0.card : ℝ) * ((2 * (Vfix.card : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) +
         (P.forbH0.card : ℝ) * ((2 * (Vfix.card : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)))) :=
        add_le_add hsum1 (add_le_add hsum0t hsum0f)
    _ = mu_pat * (2 * (Vfix.card : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by rw [hmu_eq]; ring

/-- Pure forbidden copy event at block r hitting a specific vertex z ∈ Vrem. -/
private def WitnessCfg.PureHit {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (z : Fin n) (r : Fin (2 * m)) (S' : Finset (Sym2 (Fin n))) : Prop :=
  ∃ F V_int, cfg.IsForbCopy r F V_int ∧ F ⊆ S' ∧ V_int ⊆ cfg.Vrem ∧ z ∈ V_int

private lemma WitnessCfg.pureHit_increasing {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (z : Fin n) (r : Fin (2 * m)) : IsIncreasing (cfg.PureHit z r) := by
  rintro S1 S2 h12 ⟨F, V_int, hF, hsub, hVr, hz⟩
  exact ⟨F, V_int, hF, hsub.trans h12, hVr, hz⟩

/-- Helper: pure copy of a balanced rooted graph with fixed roots hitting z has prob ≤ v / n. -/
private lemma prob_single_rooted_pure_hit_le {a b r v n : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n)
    (H : RootedGraph r v) (hbal_eq : b * v = a * H.edgeCount)
    (Eavail : Finset (Sym2 (Fin n))) (roots : Fin r → Fin n) (z : Fin n) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    bernoulliProb Eavail p (fun S' => ∃ f : Fin r ⊕ Fin v ↪ Fin n,
      (∀ i, f (.inl i) = roots i) ∧ (∃ u : Fin v, f (.inr u) = z) ∧
      rootedCopyEdges H f ⊆ S') ≤ (v : ℝ) / (n : ℝ) := by
  classical
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn
  have hp_ec : p ^ H.edgeCount = ((n : ℝ) ^ v)⁻¹ := by
    dsimp only [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (n : ℝ) v, ← Real.rpow_neg hn_pos.le]
    congr 1
    have h1 : (b : ℝ) * (v : ℝ) = (a : ℝ) * (H.edgeCount : ℝ) := by exact_mod_cast hbal_eq
    field_simp [hb_pos.ne']; linarith
  have hper_u : ∀ u : Fin v,
      bernoulliProb Eavail p (fun S' => ∃ f : Fin r ⊕ Fin v ↪ Fin n,
        (∀ i, f (.inl i) = roots i) ∧ f (.inr u) = z ∧ rootedCopyEdges H f ⊆ S') ≤ 1 / (n : ℝ) := by
    intro u
    let Fu := (Finset.univ : Finset (Fin r ⊕ Fin v ↪ Fin n)).filter fun f =>
      (∀ i, f (.inl i) = roots i) ∧ f (.inr u) = z ∧ rootedCopyEdges H f ⊆ Eavail
    have hFu_card : Fu.card ≤ n ^ (v - 1) := by
      have hc := card_rooted_ext_fixing_le roots {u} {z} Fu fun f hf => by
        have hm := (Finset.mem_filter.mp hf).2
        exact ⟨hm.1, fun u' hu' => by rw [Finset.mem_singleton.mp hu']; exact Finset.mem_singleton.mpr hm.2.1⟩
      simpa using hc
    have hv_pos : 1 ≤ v := by have := u.isLt; omega
    calc bernoulliProb Eavail p _
        ≤ bernoulliProb Eavail p (fun S' => ∃ f ∈ Fu, rootedCopyEdges H f ⊆ S') :=
          bernoulliProb_mono Eavail hp0 hp1 fun S' hS' ⟨f, hrt, huz, hsub⟩ =>
            ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt, huz, hsub.trans hS'⟩, hsub⟩
      _ ≤ ∑ f ∈ Fu, bernoulliProb Eavail p (fun S' => rootedCopyEdges H f ⊆ S') :=
          bernoulliProb_exists_le Eavail hp0 hp1 Fu _
      _ = ∑ f ∈ Fu, p ^ (rootedCopyEdges H f).card := Finset.sum_congr rfl fun f hf =>
          bernoulliProb_subset_eq Eavail _ (Finset.mem_filter.mp hf).2.2.2 p
      _ = ∑ _f ∈ Fu, p ^ H.edgeCount := Finset.sum_congr rfl fun f _ => by
          rw [rootedCopyEdges, Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]; rfl
      _ = (Fu.card : ℝ) * ((n : ℝ) ^ v)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul, hp_ec]
      _ ≤ (n : ℝ) ^ (v - 1) * ((n : ℝ) ^ v)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hFu_card) (by positivity)
      _ = 1 / (n : ℝ) := by
          have hpow : (n : ℝ) ^ v = (n : ℝ) ^ (v - 1) * (n : ℝ) := by
            conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ]
          rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos hn_pos _).ne', one_mul, one_div]
  calc bernoulliProb Eavail p _
      ≤ bernoulliProb Eavail p (fun S' => ∃ u ∈ (Finset.univ : Finset (Fin v)),
          ∃ f : Fin r ⊕ Fin v ↪ Fin n, (∀ i, f (.inl i) = roots i) ∧ f (.inr u) = z ∧ rootedCopyEdges H f ⊆ S') :=
        bernoulliProb_mono Eavail hp0 hp1 fun S' _ ⟨f, hrt, ⟨u, huz⟩, hsub⟩ => ⟨u, Finset.mem_univ _, f, hrt, huz, hsub⟩
    _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin v)), _ := bernoulliProb_exists_le Eavail hp0 hp1 Finset.univ _
    _ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin v)), (1 / (n : ℝ)) := Finset.sum_le_sum fun u _ => hper_u u
    _ = (v : ℝ) / (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-- Lemma 2: single-block pure copy hitting z ∈ Vrem has probability ≤ mu_pat * v_max / n. -/
private lemma prob_pure_hitting_z_le {a b n m : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n)
    {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v} {P : TreePattern a n}
    {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (z : Fin n) (r : Fin (2 * m)) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    let mu_pat : ℝ := ((P.forbH1.card + 2 * P.forbH0.card : ℕ) : ℝ)
    let v_max : ℕ := max H1.v H0.v
    bernoulliProb cfg.Erem p (cfg.PureHit z r) ≤ mu_pat * (v_max : ℝ) / (n : ℝ) := by
  classical
  intro p mu_pat v_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn
  have h1_le : (H1.v : ℝ) / (n : ℝ) ≤ (v_max : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_left H1.v H0.v) hn_pos.le
  have h0_le : (H0.v : ℝ) / (n : ℝ) ≤ (v_max : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_right H1.v H0.v) hn_pos.le
  have hsplit : bernoulliProb cfg.Erem p (cfg.PureHit z r) ≤
      bernoulliProb cfg.Erem p (fun S' => ∃ x ∈ P.forbH1, ∃ f : Fin 1 ⊕ Fin H1.v ↪ Fin n,
        (∀ i, f (.inl i) = cfg.φ r (.inl x)) ∧ (∃ u : Fin H1.v, f (.inr u) = z) ∧ rootedCopyEdges H1.rooted f ⊆ S') +
      (bernoulliProb cfg.Erem p (fun S' => ∃ e0 ∈ P.forbH0, ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
        (∀ i, f (.inl i) = (if i = 0 then cfg.φ r (.inl e0.1) else match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)) ∧
        (∃ u : Fin H0.v, f (.inr u) = z) ∧ rootedCopyEdges H0.rooted f ⊆ S') +
       bernoulliProb cfg.Erem p (fun S' => ∃ e0 ∈ P.forbH0, ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
        (∀ i, f (.inl i) = (if i = 0 then (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u) else cfg.φ r (.inl e0.1))) ∧
        (∃ u : Fin H0.v, f (.inr u) = z) ∧ rootedCopyEdges H0.rooted f ⊆ S')) := by
    refine le_trans (bernoulliProb_mono cfg.Erem hp0 hp1 fun S' _ ⟨F, V_int, hF, hsub, _, hz⟩ => ?_)
      (le_trans (bernoulliProb_or_le cfg.Erem hp0 hp1 _ _)
        (add_le_add le_rfl (bernoulliProb_or_le cfg.Erem hp0 hp1 _ _)))
    rcases hF with ⟨f, ⟨x, hx, h0, _⟩, rfl, rfl⟩ | ⟨f, ⟨e0, he0, hrt⟩, rfl, rfl⟩
    · rcases Finset.mem_image.mp hz with ⟨u, _, huz⟩
      exact Or.inl ⟨x, hx, f, fun i => by rw [Subsingleton.elim i 0]; exact h0, ⟨u, huz⟩, hsub⟩
    · rcases Finset.mem_image.mp hz with ⟨u, _, huz⟩
      rcases hrt with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact Or.inr (Or.inl ⟨e0, he0, f, fun i => by fin_cases i <;> simp [h0, h1], ⟨u, huz⟩, hsub⟩)
      · exact Or.inr (Or.inr ⟨e0, he0, f, fun i => by fin_cases i <;> simp [h0, h1], ⟨u, huz⟩, hsub⟩)
  have hs1 : bernoulliProb cfg.Erem p (fun S' => ∃ x ∈ P.forbH1, ∃ f : Fin 1 ⊕ Fin H1.v ↪ Fin n,
        (∀ i, f (.inl i) = cfg.φ r (.inl x)) ∧ (∃ u : Fin H1.v, f (.inr u) = z) ∧ rootedCopyEdges H1.rooted f ⊆ S') ≤
      (P.forbH1.card : ℝ) * ((v_max : ℝ) / (n : ℝ)) :=
    (bernoulliProb_exists_le cfg.Erem hp0 hp1 P.forbH1 _).trans
      ((Finset.sum_le_sum fun x _ => (prob_single_rooted_pure_hit_le ha hab hn H1.rooted H1.balanced_eq cfg.Erem (fun _ => cfg.φ r (.inl x)) z).trans h1_le).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hs0a : bernoulliProb cfg.Erem p (fun S' => ∃ e0 ∈ P.forbH0, ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
        (∀ i, f (.inl i) = (if i = 0 then cfg.φ r (.inl e0.1) else match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)) ∧
        (∃ u : Fin H0.v, f (.inr u) = z) ∧ rootedCopyEdges H0.rooted f ⊆ S') ≤
      (P.forbH0.card : ℝ) * ((v_max : ℝ) / (n : ℝ)) :=
    (bernoulliProb_exists_le cfg.Erem hp0 hp1 P.forbH0 _).trans
      ((Finset.sum_le_sum fun e0 _ => (prob_single_rooted_pure_hit_le ha hab hn H0.rooted H0.balanced_eq cfg.Erem
        (fun i => if i = 0 then cfg.φ r (.inl e0.1) else match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u) z).trans h0_le).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hs0b : bernoulliProb cfg.Erem p (fun S' => ∃ e0 ∈ P.forbH0, ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n,
        (∀ i, f (.inl i) = (if i = 0 then (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u) else cfg.φ r (.inl e0.1))) ∧
        (∃ u : Fin H0.v, f (.inr u) = z) ∧ rootedCopyEdges H0.rooted f ⊆ S') ≤
      (P.forbH0.card : ℝ) * ((v_max : ℝ) / (n : ℝ)) :=
    (bernoulliProb_exists_le cfg.Erem hp0 hp1 P.forbH0 _).trans
      ((Finset.sum_le_sum fun e0 _ => (prob_single_rooted_pure_hit_le ha hab hn H0.rooted H0.balanced_eq cfg.Erem
        (fun i => if i = 0 then (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u) else cfg.φ r (.inl e0.1)) z).trans h0_le).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hmu_eq : mu_pat = (P.forbH1.card : ℝ) + (P.forbH0.card : ℝ) + (P.forbH0.card : ℝ) := by
    dsimp only [mu_pat]; push_cast; ring
  calc bernoulliProb cfg.Erem p (cfg.PureHit z r)
      ≤ _ := hsplit
    _ ≤ (P.forbH1.card : ℝ) * ((v_max : ℝ) / (n : ℝ)) +
        ((P.forbH0.card : ℝ) * ((v_max : ℝ) / (n : ℝ)) +
         (P.forbH0.card : ℝ) * ((v_max : ℝ) / (n : ℝ))) := add_le_add hs1 (add_le_add hs0a hs0b)
    _ = mu_pat * (v_max : ℝ) / (n : ℝ) := by rw [hmu_eq]; ring

/-- Overlapping pure copy pair event at two distinct blocks r1 ≠ r2 in Im. -/
private def WitnessCfg.PureOvPair {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (r1 r2 : Fin (2 * m)) (S' : Finset (Sym2 (Fin n))) : Prop :=
  ∃ F1 V1 F2 V2, cfg.IsForbCopy r1 F1 V1 ∧ cfg.IsForbCopy r2 F2 V2 ∧
    F1 ⊆ S' ∧ F2 ⊆ S' ∧ V1 ⊆ cfg.Vrem ∧ V2 ⊆ cfg.Vrem ∧ ¬Disjoint V1 V2

private lemma WitnessCfg.pureOvPair_increasing {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (r1 r2 : Fin (2 * m)) : IsIncreasing (cfg.PureOvPair r1 r2) := by
  rintro S1 S2 h12 ⟨F1, V1, F2, V2, hF1, hF2, h1, h2, hV1, hV2, hnd⟩
  exact ⟨F1, V1, F2, V2, hF1, hF2, h1.trans h12, h2.trans h12, hV1, hV2, hnd⟩

/-- Generic bound for two overlapping pure copies of strictly balanced rooted graphs H_A, H_B
with H_B having a root-edge incident to a vertex disjoint from all endpoints of H_A. -/
private lemma prob_pure_overlap_two_rooted {a b rA vA rB vB n : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n) (hvA_pos : 1 ≤ vA)
    (HA : RootedGraph rA vA) (hbalA : b * vA = a * HA.edgeCount)
    (HB : RootedGraph rB vB) (hbalB : b * vB = a * HB.edgeCount)
    (hstrictB : ∀ W : Finset (Fin vB), W.Nonempty → W ≠ Finset.univ →
      (W.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (HB.subEdgeCount W : ℝ) ≥ 1 / (b : ℝ))
    (Eavail : Finset (Sym2 (Fin n))) (Vrem : Finset (Fin n))
    (rootsA : Fin rA → Fin n) (rootsB : Fin rB → Fin n)
    (hrootsA_out : ∀ i, rootsA i ∉ Vrem)
    (i0 : Fin rB) (u0 : Fin vB) (hB_edge : HB.graph.Adj (.inl i0) (.inr u0))
    (hi0_disj : rootsB i0 ∉ Vrem ∧ ∀ i, rootsB i0 ≠ rootsA i) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    bernoulliProb Eavail p (fun S' =>
      ∃ (f1 : Fin rA ⊕ Fin vA ↪ Fin n) (f2 : Fin rB ⊕ Fin vB ↪ Fin n),
        (∀ i, f1 (.inl i) = rootsA i) ∧ (∀ i, f2 (.inl i) = rootsB i) ∧
        (∀ u, f1 (.inr u) ∈ Vrem) ∧ (∀ u, f2 (.inr u) ∈ Vrem) ∧
        rootedCopyEdges HA f1 ⊆ S' ∧ rootedCopyEdges HB f2 ⊆ S' ∧
        ¬Disjoint (Finset.univ.image fun u => f1 (.inr u)) (Finset.univ.image fun u => f2 (.inr u))) ≤
      (2 * (vA : ℝ)) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
  classical
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn
  have hp_eA : (n : ℝ) ^ vA * p ^ HA.edgeCount = 1 := by
    dsimp only [p]
    rw [← Real.rpow_natCast (n : ℝ) vA, ← Real.rpow_natCast _ HA.edgeCount, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos]
    have h1 : (b : ℝ) * (vA : ℝ) = (a : ℝ) * (HA.edgeCount : ℝ) := by exact_mod_cast hbalA
    have : (vA : ℝ) + (-(a : ℝ) / (b : ℝ)) * (HA.edgeCount : ℝ) = 0 := by field_simp [hb_pos.ne']; linarith
    rw [this, Real.rpow_zero]
  let F1set := (Finset.univ : Finset (Fin rA ⊕ Fin vA ↪ Fin n)).filter fun f1 =>
    (∀ i, f1 (.inl i) = rootsA i) ∧ (∀ u, f1 (.inr u) ∈ Vrem) ∧ rootedCopyEdges HA f1 ⊆ Eavail
  have hF1_card : F1set.card ≤ n ^ vA := by
    have hc := card_rooted_ext_fixing_le rootsA ∅ ∅ F1set fun f1 hf1 =>
      ⟨(Finset.mem_filter.mp hf1).2.1, fun _ hu => (Finset.notMem_empty _ hu).elim⟩
    simpa using hc
  let Wne : Finset (Finset (Fin vB)) := Finset.univ.powerset.filter Finset.Nonempty
  have hper_f1 : ∀ f1 ∈ F1set,
      bernoulliProb Eavail p (fun S' => ∃ f2 : Fin rB ⊕ Fin vB ↪ Fin n,
        (∀ i, f2 (.inl i) = rootsB i) ∧ (∀ u, f2 (.inr u) ∈ Vrem) ∧
        rootedCopyEdges HA f1 ⊆ S' ∧ rootedCopyEdges HB f2 ⊆ S' ∧
        ¬Disjoint (Finset.univ.image fun u => f1 (.inr u)) (Finset.univ.image fun u => f2 (.inr u))) ≤
      p ^ HA.edgeCount * (2 * (vA : ℝ)) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
    intro f1 hf1
    have hf1_rt := (Finset.mem_filter.mp hf1).2.1
    have hf1_Vr := (Finset.mem_filter.mp hf1).2.2.1
    have hf1_sub := (Finset.mem_filter.mp hf1).2.2.2
    let V1 := Finset.univ.image fun u : Fin vA => f1 (.inr u)
    have hV1_card : V1.card = vA := by
      rw [Finset.card_image_of_injective _ (fun u1 u2 h => Sum.inr.inj (f1.injective h)),
          Finset.card_univ, Fintype.card_fin]
    have hF1_card_eq : (rootedCopyEdges HA f1).card = HA.edgeCount := by
      rw [rootedCopyEdges, Finset.card_image_of_injective _ (Sym2.map.injective f1.injective)]; rfl
    have hper_W : ∀ W ∈ Wne,
        bernoulliProb Eavail p (fun S' => ∃ f2 : Fin rB ⊕ Fin vB ↪ Fin n,
          (∀ i, f2 (.inl i) = rootsB i) ∧ (∀ u, f2 (.inr u) ∈ Vrem) ∧
          (Finset.univ.filter fun u : Fin vB => f2 (.inr u) ∈ V1) = W ∧
          rootedCopyEdges HA f1 ∪ rootedCopyEdges HB f2 ⊆ S') ≤
        p ^ HA.edgeCount * (vA : ℝ) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
      intro W hW
      have hWne : W.Nonempty := (Finset.mem_filter.mp hW).2
      have hW_le_vB : W.card ≤ vB := by
        calc W.card ≤ (Finset.univ : Finset (Fin vB)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = vB := Fintype.card_fin vB
      let F2W := (Finset.univ : Finset (Fin rB ⊕ Fin vB ↪ Fin n)).filter fun f2 =>
        (∀ i, f2 (.inl i) = rootsB i) ∧ (∀ u, f2 (.inr u) ∈ Vrem) ∧
        (Finset.univ.filter fun u : Fin vB => f2 (.inr u) ∈ V1) = W ∧
        rootedCopyEdges HB f2 ⊆ Eavail
      have hF2W_card : F2W.card ≤ vA ^ W.card * n ^ (vB - W.card) := by
        have hc := card_rooted_ext_fixing_le rootsB W V1 F2W fun f2 hf2 => by
          have hm := (Finset.mem_filter.mp hf2).2
          exact ⟨hm.1, fun u hu => by rw [← hm.2.2.1] at hu; exact (Finset.mem_filter.mp hu).2⟩
        rwa [hV1_card] at hc
      have hper_f2 : ∀ f2 ∈ F2W,
          bernoulliProb Eavail p (fun S' => rootedCopyEdges HA f1 ∪ rootedCopyEdges HB f2 ⊆ S') ≤
            if W = Finset.univ then p ^ HA.edgeCount * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))
            else p ^ HA.edgeCount * p ^ (HB.edgeCount - HB.subEdgeCount W) := by
        intro f2 hf2
        have hm := (Finset.mem_filter.mp hf2).2
        rw [bernoulliProb_subset_eq Eavail _ (Finset.union_subset hf1_sub hm.2.2.2) p]
        split_ifs with hWu
        · -- Root edge s(f2 (.inl i0), f2 (.inr u0)) ∈ F2 \ F1!
          have hed_mem : s(f2 (.inl i0), f2 (.inr u0)) ∈ rootedCopyEdges HB f2 \ rootedCopyEdges HA f1 := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨s(.inl i0, .inr u0),
              HB.graph.mem_edgeFinset.mpr hB_edge, rfl⟩, fun hIn1 => ?_⟩
            rcases Finset.mem_image.mp hIn1 with ⟨e1, _, heq⟩
            have hmem1 : f2 (.inl i0) ∈ Sym2.map f1 e1 := by rw [heq]; simp
            rcases Sym2.mem_map.mp hmem1 with ⟨z1, _, hz1⟩
            rw [hm.1 i0] at hz1
            cases z1 with
            | inl i1 => rw [hf1_rt i1] at hz1; exact hi0_disj.2 i1 hz1.symm
            | inr u1 => exact hi0_disj.1 (hz1 ▸ hf1_Vr u1)
          have hcard_ge : HA.edgeCount + 1 ≤ (rootedCopyEdges HA f1 ∪ rootedCopyEdges HB f2).card := by
            have hd := Finset.card_union_of_disjoint (s := rootedCopyEdges HA f1)
              (t := rootedCopyEdges HB f2 \ rootedCopyEdges HA f1) disjoint_sdiff_self_right
            rw [Finset.union_sdiff_self_eq_union, hF1_card_eq] at hd
            have h1 : 1 ≤ (rootedCopyEdges HB f2 \ rootedCopyEdges HA f1).card := Finset.card_pos.mpr ⟨_, hed_mem⟩
            omega
          calc p ^ (rootedCopyEdges HA f1 ∪ rootedCopyEdges HB f2).card
              ≤ p ^ (HA.edgeCount + 1) := pow_le_pow_of_le_one hp0 hp1 hcard_ge
            _ = p ^ HA.edgeCount * p := by rw [pow_succ]
            _ ≤ p ^ HA.edgeCount * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
                refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
                have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
                rw [neg_div, neg_div, neg_le_neg_iff]
                exact div_le_div_of_nonneg_right ha1 hb_pos.le
        · -- Edges of F2 with an endpoint outside V1 ∪ range(rootsB) cannot be in F1
          have hout_sub : ((rootedCopyEdges HB f2).filter fun ed => ∃ w ∈ ed, w ∉ V1 ∪ Finset.univ.image rootsB) ⊆
              rootedCopyEdges HB f2 \ rootedCopyEdges HA f1 := by
            intro ed hed
            rcases Finset.mem_filter.mp hed with ⟨hed2, w, hwe, hw_out⟩
            refine Finset.mem_sdiff.mpr ⟨hed2, fun hed1 => ?_⟩
            rcases Finset.mem_image.mp hed1 with ⟨e1, _, rfl⟩
            rcases Sym2.mem_map.mp hwe with ⟨z1, _, rfl⟩
            cases z1 with
            | inr u1 => exact hw_out (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u1)))
            | inl i1 =>
              -- f1 (.inl i1) = rootsA i1 ∉ Vrem; also f1 (.inl i1) ∈ ed ∈ F2, so it must be a root of f2!
              rcases Finset.mem_image.mp hed2 with ⟨e2, _, heq2⟩
              have hm2 : f1 (.inl i1) ∈ Sym2.map f2 e2 := by rw [heq2]; exact hwe
              rcases Sym2.mem_map.mp hm2 with ⟨z2, _, hz2⟩
              cases z2 with
              | inr u2 => exact hrootsA_out i1 (hf1_rt i1 ▸ hz2 ▸ hm.2.1 u2)
              | inl i2 => exact hw_out (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i2, Finset.mem_univ _, (hm.1 i2).symm.trans hz2⟩))
          have hTeq : (Finset.univ.filter fun u : Fin vB => f2 (.inr u) ∈ V1 ∪ Finset.univ.image rootsB) = W := by
            rw [← hm.2.2.1]; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · rintro (h | h); exact h
              rcases Finset.mem_image.mp h with ⟨i2, _, hi2⟩
              have hc := f2.injective ((hm.1 i2).trans hi2); cases hc
            · exact Or.inl
          have hge := (edgeSet_outside_Vfix_card_ge HB f2 (V1 ∪ Finset.univ.image rootsB)).trans
            (Finset.card_le_card hout_sub)
          rw [hTeq] at hge
          have hcard_ge : HA.edgeCount + (HB.edgeCount - HB.subEdgeCount W) ≤
              (rootedCopyEdges HA f1 ∪ rootedCopyEdges HB f2).card := by
            have hd := Finset.card_union_of_disjoint (s := rootedCopyEdges HA f1)
              (t := rootedCopyEdges HB f2 \ rootedCopyEdges HA f1) disjoint_sdiff_self_right
            rw [Finset.union_sdiff_self_eq_union, hF1_card_eq] at hd
            omega
          calc p ^ (rootedCopyEdges HA f1 ∪ rootedCopyEdges HB f2).card
              ≤ p ^ (HA.edgeCount + (HB.edgeCount - HB.subEdgeCount W)) := pow_le_pow_of_le_one hp0 hp1 hcard_ge
            _ = p ^ HA.edgeCount * p ^ (HB.edgeCount - HB.subEdgeCount W) := pow_add p _ _
      have hprob_W : bernoulliProb Eavail p (fun S' => ∃ f2 : Fin rB ⊕ Fin vB ↪ Fin n,
          (∀ i, f2 (.inl i) = rootsB i) ∧ (∀ u, f2 (.inr u) ∈ Vrem) ∧
          (Finset.univ.filter fun u : Fin vB => f2 (.inr u) ∈ V1) = W ∧
          rootedCopyEdges HA f1 ∪ rootedCopyEdges HB f2 ⊆ S') ≤ (F2W.card : ℝ) *
          (if W = Finset.univ then p ^ HA.edgeCount * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))
           else p ^ HA.edgeCount * p ^ (HB.edgeCount - HB.subEdgeCount W)) := by
        calc bernoulliProb Eavail p _
            ≤ bernoulliProb Eavail p (fun S' => ∃ f2 ∈ F2W, rootedCopyEdges HA f1 ∪ rootedCopyEdges HB f2 ⊆ S') :=
              bernoulliProb_mono Eavail hp0 hp1 fun S' hS' ⟨f2, hrt, hVr, hWeq, hsub⟩ =>
                ⟨f2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt, hVr, hWeq,
                  Finset.subset_union_right.trans (hsub.trans hS')⟩, hsub⟩
          _ ≤ ∑ f2 ∈ F2W, bernoulliProb Eavail p (fun S' => rootedCopyEdges HA f1 ∪ rootedCopyEdges HB f2 ⊆ S') :=
              bernoulliProb_exists_le Eavail hp0 hp1 F2W _
          _ ≤ ∑ _f2 ∈ F2W, _ := Finset.sum_le_sum hper_f2
          _ = (F2W.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      refine le_trans hprob_W ?_
      have hvApow : (vA : ℝ) ^ W.card ≤ (vA : ℝ) ^ vB := pow_le_pow_right₀ (by exact_mod_cast hvA_pos) hW_le_vB
      split_ifs with hWu
      · have hWc : W.card = vB := by rw [hWu, Finset.card_univ, Fintype.card_fin]
        have hF2W_r : (F2W.card : ℝ) ≤ (vA : ℝ) ^ vB := by
          rw [hWc, Nat.sub_self, pow_zero, mul_one] at hF2W_card; exact_mod_cast hF2W_card
        calc (F2W.card : ℝ) * (p ^ HA.edgeCount * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)))
            ≤ (vA : ℝ) ^ vB * (p ^ HA.edgeCount * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) :=
              mul_le_mul_of_nonneg_right hF2W_r (mul_nonneg (pow_nonneg hp0 _) (Real.rpow_nonneg hn_pos.le _))
          _ = p ^ HA.edgeCount * (vA : ℝ) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by ring
      · have hF2W_r : (F2W.card : ℝ) ≤ (vA : ℝ) ^ vB * (n : ℝ) ^ (vB - W.card) :=
          le_trans (by exact_mod_cast hF2W_card) (mul_le_mul_of_nonneg_right hvApow (by positivity))
        have hsub_le_ec : HB.subEdgeCount W ≤ HB.edgeCount := HB.subEdgeCount_le_edgeCount W
        have hbalB_r : (vB : ℝ) = ((a : ℝ) / (b : ℝ)) * (HB.edgeCount : ℝ) := by
          have h1 : (b : ℝ) * (vB : ℝ) = (a : ℝ) * (HB.edgeCount : ℝ) := by exact_mod_cast hbalB
          rw [div_mul_eq_mul_div, eq_div_iff hb_pos.ne']; linarith
        have hexp : (n : ℝ) ^ (vB - W.card) * p ^ (HB.edgeCount - HB.subEdgeCount W) ≤
            (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
          dsimp only [p]
          rw [← Real.rpow_natCast (n : ℝ) (vB - W.card), ← Real.rpow_natCast _ (HB.edgeCount - HB.subEdgeCount W),
              ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
          rw [Nat.cast_sub hW_le_vB, Nat.cast_sub hsub_le_ec]
          have hst := hstrictB W hWne hWu
          have heq_e : ((vB : ℝ) - (W.card : ℝ)) + (-(a : ℝ) / (b : ℝ)) * ((HB.edgeCount : ℝ) - (HB.subEdgeCount W : ℝ)) =
              -((W.card : ℝ) - ((a : ℝ) / (b : ℝ)) * (HB.subEdgeCount W : ℝ)) := by
            rw [hbalB_r]; ring
          rw [heq_e, neg_div]; linarith
        calc (F2W.card : ℝ) * (p ^ HA.edgeCount * p ^ (HB.edgeCount - HB.subEdgeCount W))
            ≤ ((vA : ℝ) ^ vB * (n : ℝ) ^ (vB - W.card)) * (p ^ HA.edgeCount * p ^ (HB.edgeCount - HB.subEdgeCount W)) :=
              mul_le_mul_of_nonneg_right hF2W_r (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hp0 _))
          _ = p ^ HA.edgeCount * (vA : ℝ) ^ vB * ((n : ℝ) ^ (vB - W.card) * p ^ (HB.edgeCount - HB.subEdgeCount W)) := by ring
          _ ≤ p ^ HA.edgeCount * (vA : ℝ) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
    have hWne_card : (Wne.card : ℝ) ≤ (2 : ℝ) ^ vB := by
      have h1 : Wne.card ≤ 2 ^ vB := by
        calc Wne.card ≤ (Finset.univ : Finset (Fin vB)).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ vB := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast h1
    calc bernoulliProb Eavail p _
        ≤ bernoulliProb Eavail p (fun S' => ∃ W ∈ Wne, ∃ f2 : Fin rB ⊕ Fin vB ↪ Fin n,
            (∀ i, f2 (.inl i) = rootsB i) ∧ (∀ u, f2 (.inr u) ∈ Vrem) ∧
            (Finset.univ.filter fun u : Fin vB => f2 (.inr u) ∈ V1) = W ∧
            rootedCopyEdges HA f1 ∪ rootedCopyEdges HB f2 ⊆ S') :=
          bernoulliProb_mono Eavail hp0 hp1 fun S' _ ⟨f2, hrt, hVr, h1, h2, hnd⟩ => by
            rcases Finset.not_disjoint_iff.mp hnd with ⟨w, hw1, hw2⟩
            rcases Finset.mem_image.mp hw2 with ⟨u2, _, rfl⟩
            exact ⟨Finset.univ.filter (fun u => f2 (.inr u) ∈ V1),
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
                ⟨u2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩⟩⟩,
              f2, hrt, hVr, rfl, Finset.union_subset h1 h2⟩
      _ ≤ ∑ W ∈ Wne, _ := bernoulliProb_exists_le Eavail hp0 hp1 Wne _
      _ ≤ ∑ _W ∈ Wne, (p ^ HA.edgeCount * (vA : ℝ) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := Finset.sum_le_sum hper_W
      _ = (Wne.card : ℝ) * (p ^ HA.edgeCount * (vA : ℝ) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ vB * (p ^ HA.edgeCount * (vA : ℝ) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) :=
          mul_le_mul_of_nonneg_right hWne_card (by positivity)
      _ = p ^ HA.edgeCount * (2 * (vA : ℝ)) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by rw [mul_pow]; ring
  calc bernoulliProb Eavail p _
      ≤ bernoulliProb Eavail p (fun S' => ∃ f1 ∈ F1set, ∃ f2 : Fin rB ⊕ Fin vB ↪ Fin n,
          (∀ i, f2 (.inl i) = rootsB i) ∧ (∀ u, f2 (.inr u) ∈ Vrem) ∧
          rootedCopyEdges HA f1 ⊆ S' ∧ rootedCopyEdges HB f2 ⊆ S' ∧
          ¬Disjoint (Finset.univ.image fun u => f1 (.inr u)) (Finset.univ.image fun u => f2 (.inr u))) :=
        bernoulliProb_mono Eavail hp0 hp1 fun S' hS' ⟨f1, f2, hrt1, hrt2, hVr1, hVr2, h1, h2, hnd⟩ =>
          ⟨f1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt1, hVr1, h1.trans hS'⟩, f2, hrt2, hVr2, h1, h2, hnd⟩
    _ ≤ ∑ f1 ∈ F1set, _ := bernoulliProb_exists_le Eavail hp0 hp1 F1set _
    _ ≤ ∑ _f1 ∈ F1set, (p ^ HA.edgeCount * (2 * (vA : ℝ)) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) :=
        Finset.sum_le_sum hper_f1
    _ = (F1set.card : ℝ) * (p ^ HA.edgeCount * (2 * (vA : ℝ)) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ vA * (p ^ HA.edgeCount * (2 * (vA : ℝ)) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hF1_card) (by positivity)
    _ = ((n : ℝ) ^ vA * p ^ HA.edgeCount) * ((2 * (vA : ℝ)) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by ring
    _ = (2 * (vA : ℝ)) ^ vB * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by rw [hp_eA, one_mul]

/-- Lemma 3: overlapping pure copy pair at two distinct blocks r1 ≠ r2 in Im. -/
private lemma prob_pure_overlap_pair_le {a b n m : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n)
    {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v} {P : TreePattern a n}
    {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    {r1 r2 : Fin (2 * m)} (hr1 : r1 ∈ cfg.Im) (hr2 : r2 ∈ cfg.Im) (hne : r1 ≠ r2) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    let mu_pat : ℝ := ((P.forbH1.card + 2 * P.forbH0.card : ℕ) : ℝ)
    let v_max : ℕ := max H1.v H0.v
    bernoulliProb cfg.Erem p (cfg.PureOvPair r1 r2) ≤
      mu_pat ^ 2 * (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
  classical
  intro p mu_pat v_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn
  have hdisjB : Disjoint (vertexBlock P.U (2 * m) r1) (vertexBlock P.U (2 * m) r2) :=
    vertexBlock_disjoint P.U (2 * m) hne
  -- Index all forbidden root specifications at a block r by Finset Targ = forbH1 ⊕ (forbH0 × Bool)
  let Targ : Finset (Fin (P.numRoot + P.numChild) ⊕ ((Fin (P.numRoot + P.numChild) × (Fin (P.numRoot + P.numChild) ⊕ Fin n)) × Bool)) :=
    (P.forbH1.image Sum.inl) ∪ ((P.forbH0 ×ˢ (Finset.univ : Finset Bool)).image Sum.inr)
  have hTarg_card : (Targ.card : ℝ) ≤ mu_pat := by
    have h1 : Targ.card ≤ P.forbH1.card + 2 * P.forbH0.card := by
      calc Targ.card
          ≤ (P.forbH1.image Sum.inl).card + ((P.forbH0 ×ˢ (Finset.univ : Finset Bool)).image Sum.inr).card :=
            Finset.card_union_le _ _
        _ ≤ P.forbH1.card + (P.forbH0 ×ˢ (Finset.univ : Finset Bool)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = P.forbH1.card + 2 * P.forbH0.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]; ring
    dsimp only [mu_pat]; exact_mod_cast h1
  let hφ_in_Vbase : ∀ r ∈ cfg.Im, ∀ z, cfg.φ r z ∈ cfg.Vbase := fun r hr z =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩)
  let hφ_not_Vrem : ∀ r ∈ cfg.Im, ∀ z, cfg.φ r z ∉ cfg.Vrem := fun r hr z h =>
    (Finset.mem_sdiff.mp h).2 (hφ_in_Vbase r hr z)
  let hU_not_Vrem : ∀ u ∈ P.U, u ∉ cfg.Vrem := fun u hu h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hu)
  let hB2_ne_B1U : ∀ z : OmegaV H1 H0 P, ∀ w, (w ∈ vertexBlock P.U (2 * m) r1 ∨ w ∈ P.U) → cfg.φ r2 z ≠ w :=
    fun z w hw heq => by
      have hz2 := cfg.hφB r2 hr2 z
      rw [heq] at hz2
      rcases hw with h1 | hU
      · exact Finset.disjoint_left.mp hdisjB h1 hz2
      · exact vertexBlock_not_in_U P.U (2 * m) r2 hz2 hU
  let EvPair (t1 t2 : Fin (P.numRoot + P.numChild) ⊕ ((Fin (P.numRoot + P.numChild) × (Fin (P.numRoot + P.numChild) ⊕ Fin n)) × Bool))
      (S' : Finset (Sym2 (Fin n))) : Prop :=
    match t1, t2 with
    | .inl x1, .inl x2 =>
      ∃ (f1 : Fin 1 ⊕ Fin H1.v ↪ Fin n) (f2 : Fin 1 ⊕ Fin H1.v ↪ Fin n),
        (∀ i, f1 (.inl i) = cfg.φ r1 (.inl x1)) ∧ (∀ i, f2 (.inl i) = cfg.φ r2 (.inl x2)) ∧
        (∀ u, f1 (.inr u) ∈ cfg.Vrem) ∧ (∀ u, f2 (.inr u) ∈ cfg.Vrem) ∧
        rootedCopyEdges H1.rooted f1 ⊆ S' ∧ rootedCopyEdges H1.rooted f2 ⊆ S' ∧
        ¬Disjoint (Finset.univ.image fun u => f1 (.inr u)) (Finset.univ.image fun u => f2 (.inr u))
    | .inl x1, .inr (e2, d2) =>
      ∃ (f1 : Fin 1 ⊕ Fin H1.v ↪ Fin n) (f2 : Fin 2 ⊕ Fin H0.v ↪ Fin n),
        (∀ i, f1 (.inl i) = cfg.φ r1 (.inl x1)) ∧
        (∀ i, f2 (.inl i) = if d2 then (if i = 0 then cfg.φ r2 (.inl e2.1) else match e2.2 with | .inl q => cfg.φ r2 (.inl q) | .inr u => u)
          else (if i = 0 then (match e2.2 with | .inl q => cfg.φ r2 (.inl q) | .inr u => u) else cfg.φ r2 (.inl e2.1))) ∧
        (∀ u, f1 (.inr u) ∈ cfg.Vrem) ∧ (∀ u, f2 (.inr u) ∈ cfg.Vrem) ∧
        rootedCopyEdges H1.rooted f1 ⊆ S' ∧ rootedCopyEdges H0.rooted f2 ⊆ S' ∧
        ¬Disjoint (Finset.univ.image fun u => f1 (.inr u)) (Finset.univ.image fun u => f2 (.inr u))
    | .inr (e1, d1), .inl x2 =>
      ∃ (f1 : Fin 2 ⊕ Fin H0.v ↪ Fin n) (f2 : Fin 1 ⊕ Fin H1.v ↪ Fin n),
        (∀ i, f1 (.inl i) = if d1 then (if i = 0 then cfg.φ r1 (.inl e1.1) else match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u)
          else (if i = 0 then (match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u) else cfg.φ r1 (.inl e1.1))) ∧
        (∀ i, f2 (.inl i) = cfg.φ r2 (.inl x2)) ∧
        (∀ u, f1 (.inr u) ∈ cfg.Vrem) ∧ (∀ u, f2 (.inr u) ∈ cfg.Vrem) ∧
        rootedCopyEdges H0.rooted f1 ⊆ S' ∧ rootedCopyEdges H1.rooted f2 ⊆ S' ∧
        ¬Disjoint (Finset.univ.image fun u => f1 (.inr u)) (Finset.univ.image fun u => f2 (.inr u))
    | .inr (e1, d1), .inr (e2, d2) =>
      ∃ (f1 : Fin 2 ⊕ Fin H0.v ↪ Fin n) (f2 : Fin 2 ⊕ Fin H0.v ↪ Fin n),
        (∀ i, f1 (.inl i) = if d1 then (if i = 0 then cfg.φ r1 (.inl e1.1) else match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u)
          else (if i = 0 then (match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u) else cfg.φ r1 (.inl e1.1))) ∧
        (∀ i, f2 (.inl i) = if d2 then (if i = 0 then cfg.φ r2 (.inl e2.1) else match e2.2 with | .inl q => cfg.φ r2 (.inl q) | .inr u => u)
          else (if i = 0 then (match e2.2 with | .inl q => cfg.φ r2 (.inl q) | .inr u => u) else cfg.φ r2 (.inl e2.1))) ∧
        (∀ u, f1 (.inr u) ∈ cfg.Vrem) ∧ (∀ u, f2 (.inr u) ∈ cfg.Vrem) ∧
        rootedCopyEdges H0.rooted f1 ⊆ S' ∧ rootedCopyEdges H0.rooted f2 ⊆ S' ∧
        ¬Disjoint (Finset.univ.image fun u => f1 (.inr u)) (Finset.univ.image fun u => f2 (.inr u))
  have hmono_pow : ∀ vA vB : ℕ, vA ≤ v_max → vB ≤ v_max →
      (2 * (vA : ℝ)) ^ vB ≤ (2 * (v_max : ℝ)) ^ v_max := fun vA vB hA hB => by
    have hv1 : (1 : ℝ) ≤ 2 * (v_max : ℝ) := by
      have : 1 ≤ v_max := le_trans H1.hv_pos (le_max_left _ _)
      have : (1 : ℝ) ≤ (v_max : ℝ) := by exact_mod_cast this
      linarith
    calc (2 * (vA : ℝ)) ^ vB ≤ (2 * (v_max : ℝ)) ^ vB :=
          pow_le_pow_left₀ (by positivity) (by gcongr) _
      _ ≤ (2 * (v_max : ℝ)) ^ v_max := pow_le_pow_right₀ hv1 hB
  have hper_t : ∀ q ∈ Targ ×ˢ Targ,
      bernoulliProb cfg.Erem p (EvPair q.1 q.2) ≤ (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
    intro ⟨t1, t2⟩ hq
    rcases Finset.mem_product.mp hq with ⟨ht1, ht2⟩
    have hroots_in_B1U : ∀ (e1 : Fin (P.numRoot + P.numChild) × (Fin (P.numRoot + P.numChild) ⊕ Fin n)),
        e1 ∈ P.forbH0 → ∀ (d1 : Bool) (i : Fin 2),
          (if d1 then (if i = 0 then cfg.φ r1 (.inl e1.1) else match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u)
           else (if i = 0 then (match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u) else cfg.φ r1 (.inl e1.1))) ∈
          vertexBlock P.U (2 * m) r1 ∨
          (if d1 then (if i = 0 then cfg.φ r1 (.inl e1.1) else match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u)
           else (if i = 0 then (match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u) else cfg.φ r1 (.inl e1.1))) ∈ P.U := by
      intro e1 he1 d1 i
      cases d1 <;> fin_cases i <;> simp only [↓reduceIte, Bool.false_eq_true, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero]
      · cases h2 : e1.2 with
        | inl q => exact Or.inl (cfg.hφB r1 hr1 (.inl q))
        | inr u => exact Or.inr (P.forbH0_in_U e1 he1 u h2)
      · exact Or.inl (cfg.hφB r1 hr1 (.inl e1.1))
      · exact Or.inl (cfg.hφB r1 hr1 (.inl e1.1))
      · cases h2 : e1.2 with
        | inl q => exact Or.inl (cfg.hφB r1 hr1 (.inl q))
        | inr u => exact Or.inr (P.forbH0_in_U e1 he1 u h2)
    have hroots_out_Vrem : ∀ (e1 : Fin (P.numRoot + P.numChild) × (Fin (P.numRoot + P.numChild) ⊕ Fin n)),
        e1 ∈ P.forbH0 → ∀ (d1 : Bool) (i : Fin 2),
          (if d1 then (if i = 0 then cfg.φ r1 (.inl e1.1) else match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u)
           else (if i = 0 then (match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u) else cfg.φ r1 (.inl e1.1))) ∉ cfg.Vrem := by
      intro e1 he1 d1 i
      cases d1 <;> fin_cases i <;> simp only [↓reduceIte, Bool.false_eq_true, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero]
      · cases h2 : e1.2 with
        | inl q => exact hφ_not_Vrem r1 hr1 (.inl q)
        | inr u => exact hU_not_Vrem u (P.forbH0_in_U e1 he1 u h2)
      · exact hφ_not_Vrem r1 hr1 (.inl e1.1)
      · exact hφ_not_Vrem r1 hr1 (.inl e1.1)
      · cases h2 : e1.2 with
        | inl q => exact hφ_not_Vrem r1 hr1 (.inl q)
        | inr u => exact hU_not_Vrem u (P.forbH0_in_U e1 he1 u h2)
    cases t1 with
    | inl x1 =>
      cases t2 with
      | inl x2 =>
        have h := prob_pure_overlap_two_rooted ha hab hn H1.hv_pos H1.rooted H1.balanced_eq H1.rooted H1.balanced_eq
          H1.strict_balance cfg.Erem cfg.Vrem (fun _ => cfg.φ r1 (.inl x1)) (fun _ => cfg.φ r2 (.inl x2))
          (fun _ => hφ_not_Vrem r1 hr1 (.inl x1)) 0 H1.special H1.root_adj_special
          ⟨hφ_not_Vrem r2 hr2 (.inl x2), fun _ => hB2_ne_B1U (.inl x2) _ (Or.inl (cfg.hφB r1 hr1 (.inl x1)))⟩
        exact le_trans h (mul_le_mul_of_nonneg_right (hmono_pow H1.v H1.v (le_max_left _ _) (le_max_left _ _)) (Real.rpow_nonneg hn_pos.le _))
      | inr p2 =>
        rcases p2 with ⟨e2, d2⟩
        let roots2 : Fin 2 → Fin n := fun i =>
          if d2 then (if i = 0 then cfg.φ r2 (.inl e2.1) else match e2.2 with | .inl q => cfg.φ r2 (.inl q) | .inr u => u)
          else (if i = 0 then (match e2.2 with | .inl q => cfg.φ r2 (.inl q) | .inr u => u) else cfg.φ r2 (.inl e2.1))
        cases d2
        · have h := prob_pure_overlap_two_rooted ha hab hn H1.hv_pos H1.rooted H1.balanced_eq H0.rooted H0.balanced_eq
            H0.strict_balance cfg.Erem cfg.Vrem (fun _ => cfg.φ r1 (.inl x1)) roots2
            (fun _ => hφ_not_Vrem r1 hr1 (.inl x1)) 1 H0.r2_nbr H0.r2_adj
            ⟨by simpa [roots2] using hφ_not_Vrem r2 hr2 (.inl e2.1),
             fun _ => by simpa [roots2] using hB2_ne_B1U (.inl e2.1) _ (Or.inl (cfg.hφB r1 hr1 (.inl x1)))⟩
          exact le_trans h (mul_le_mul_of_nonneg_right (hmono_pow H1.v H0.v (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg hn_pos.le _))
        · have h := prob_pure_overlap_two_rooted ha hab hn H1.hv_pos H1.rooted H1.balanced_eq H0.rooted H0.balanced_eq
            H0.strict_balance cfg.Erem cfg.Vrem (fun _ => cfg.φ r1 (.inl x1)) roots2
            (fun _ => hφ_not_Vrem r1 hr1 (.inl x1)) 0 H0.r1_nbr H0.r1_adj
            ⟨by simpa [roots2] using hφ_not_Vrem r2 hr2 (.inl e2.1),
             fun _ => by simpa [roots2] using hB2_ne_B1U (.inl e2.1) _ (Or.inl (cfg.hφB r1 hr1 (.inl x1)))⟩
          exact le_trans h (mul_le_mul_of_nonneg_right (hmono_pow H1.v H0.v (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg hn_pos.le _))
    | inr p1 =>
      rcases p1 with ⟨e1, d1⟩
      have he1 : e1 ∈ P.forbH0 := by
        rcases Finset.mem_union.mp ht1 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
        · rcases Finset.mem_image.mp h2 with ⟨⟨e1', d1'⟩, hm, heq⟩
          have := Sum.inr.inj heq; rcases Prod.mk.inj this with ⟨rfl, _⟩
          exact (Finset.mem_product.mp hm).1
      let roots1 : Fin 2 → Fin n := fun i =>
        if d1 then (if i = 0 then cfg.φ r1 (.inl e1.1) else match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u)
        else (if i = 0 then (match e1.2 with | .inl q => cfg.φ r1 (.inl q) | .inr u => u) else cfg.φ r1 (.inl e1.1))
      cases t2 with
      | inl x2 =>
        have h := prob_pure_overlap_two_rooted ha hab hn H0.hv_pos H0.rooted H0.balanced_eq H1.rooted H1.balanced_eq
          H1.strict_balance cfg.Erem cfg.Vrem roots1 (fun _ => cfg.φ r2 (.inl x2))
          (hroots_out_Vrem e1 he1 d1) 0 H1.special H1.root_adj_special
          ⟨hφ_not_Vrem r2 hr2 (.inl x2), fun i => hB2_ne_B1U (.inl x2) _ (hroots_in_B1U e1 he1 d1 i)⟩
        exact le_trans h (mul_le_mul_of_nonneg_right (hmono_pow H0.v H1.v (le_max_right _ _) (le_max_left _ _)) (Real.rpow_nonneg hn_pos.le _))
      | inr p2 =>
        rcases p2 with ⟨e2, d2⟩
        let roots2 : Fin 2 → Fin n := fun i =>
          if d2 then (if i = 0 then cfg.φ r2 (.inl e2.1) else match e2.2 with | .inl q => cfg.φ r2 (.inl q) | .inr u => u)
          else (if i = 0 then (match e2.2 with | .inl q => cfg.φ r2 (.inl q) | .inr u => u) else cfg.φ r2 (.inl e2.1))
        cases d2
        · have h := prob_pure_overlap_two_rooted ha hab hn H0.hv_pos H0.rooted H0.balanced_eq H0.rooted H0.balanced_eq
            H0.strict_balance cfg.Erem cfg.Vrem roots1 roots2
            (hroots_out_Vrem e1 he1 d1) 1 H0.r2_nbr H0.r2_adj
            ⟨by simpa [roots2] using hφ_not_Vrem r2 hr2 (.inl e2.1),
             fun i => by simpa [roots2, roots1] using hB2_ne_B1U (.inl e2.1) _ (hroots_in_B1U e1 he1 d1 i)⟩
          exact le_trans h (mul_le_mul_of_nonneg_right (hmono_pow H0.v H0.v (le_max_right _ _) (le_max_right _ _)) (Real.rpow_nonneg hn_pos.le _))
        · have h := prob_pure_overlap_two_rooted ha hab hn H0.hv_pos H0.rooted H0.balanced_eq H0.rooted H0.balanced_eq
            H0.strict_balance cfg.Erem cfg.Vrem roots1 roots2
            (hroots_out_Vrem e1 he1 d1) 0 H0.r1_nbr H0.r1_adj
            ⟨by simpa [roots2] using hφ_not_Vrem r2 hr2 (.inl e2.1),
             fun i => by simpa [roots2, roots1] using hB2_ne_B1U (.inl e2.1) _ (hroots_in_B1U e1 he1 d1 i)⟩
          exact le_trans h (mul_le_mul_of_nonneg_right (hmono_pow H0.v H0.v (le_max_right _ _) (le_max_right _ _)) (Real.rpow_nonneg hn_pos.le _))
  have hcov : ∀ S' ⊆ cfg.Erem, cfg.PureOvPair r1 r2 S' → ∃ q ∈ Targ ×ˢ Targ, EvPair q.1 q.2 S' := by
    intro S' _ ⟨F1, V1, F2, V2, hF1, hF2, h1, h2, hV1, hV2, hnd⟩
    rcases hF1 with ⟨f1, ⟨x1, hx1, h1_0, _⟩, rfl, rfl⟩ | ⟨f1, ⟨e1, he1, hrt1⟩, rfl, rfl⟩ <;>
    rcases hF2 with ⟨f2, ⟨x2, hx2, h2_0, _⟩, rfl, rfl⟩ | ⟨f2, ⟨e2, he2, hrt2⟩, rfl, rfl⟩
    · refine ⟨(.inl x1, .inl x2), Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx1),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx2)⟩, f1, f2,
        fun i => by rw [Subsingleton.elim i 0]; exact h1_0, fun i => by rw [Subsingleton.elim i 0]; exact h2_0,
        fun u => hV1 (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
        fun u => hV2 (Finset.mem_image_of_mem _ (Finset.mem_univ u)), h1, h2, hnd⟩
    · rcases hrt2 with ⟨h2_0, h2_1⟩ | ⟨h2_1, h2_0⟩
      · refine ⟨(.inl x1, .inr (e2, true)), Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx1),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he2, Finset.mem_univ _⟩))⟩,
          f1, f2, fun i => by rw [Subsingleton.elim i 0]; exact h1_0,
          fun i => by fin_cases i <;> simp [h2_0, h2_1],
          fun u => hV1 (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
          fun u => hV2 (Finset.mem_image_of_mem _ (Finset.mem_univ u)), h1, h2, hnd⟩
      · refine ⟨(.inl x1, .inr (e2, false)), Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx1),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he2, Finset.mem_univ _⟩))⟩,
          f1, f2, fun i => by rw [Subsingleton.elim i 0]; exact h1_0,
          fun i => by fin_cases i <;> simp [h2_0, h2_1],
          fun u => hV1 (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
          fun u => hV2 (Finset.mem_image_of_mem _ (Finset.mem_univ u)), h1, h2, hnd⟩
    · rcases hrt1 with ⟨h1_0, h1_1⟩ | ⟨h1_1, h1_0⟩
      · refine ⟨(.inr (e1, true), .inl x2), Finset.mem_product.mpr ⟨
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he1, Finset.mem_univ _⟩)),
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx2)⟩,
          f1, f2, fun i => by fin_cases i <;> simp [h1_0, h1_1],
          fun i => by rw [Subsingleton.elim i 0]; exact h2_0,
          fun u => hV1 (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
          fun u => hV2 (Finset.mem_image_of_mem _ (Finset.mem_univ u)), h1, h2, hnd⟩
      · refine ⟨(.inr (e1, false), .inl x2), Finset.mem_product.mpr ⟨
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he1, Finset.mem_univ _⟩)),
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx2)⟩,
          f1, f2, fun i => by fin_cases i <;> simp [h1_0, h1_1],
          fun i => by rw [Subsingleton.elim i 0]; exact h2_0,
          fun u => hV1 (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
          fun u => hV2 (Finset.mem_image_of_mem _ (Finset.mem_univ u)), h1, h2, hnd⟩
    · rcases hrt1 with ⟨h1_0, h1_1⟩ | ⟨h1_1, h1_0⟩ <;> rcases hrt2 with ⟨h2_0, h2_1⟩ | ⟨h2_1, h2_0⟩
      · refine ⟨(.inr (e1, true), .inr (e2, true)), Finset.mem_product.mpr ⟨
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he1, Finset.mem_univ _⟩)),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he2, Finset.mem_univ _⟩))⟩,
          f1, f2, fun i => by fin_cases i <;> simp [h1_0, h1_1], fun i => by fin_cases i <;> simp [h2_0, h2_1],
          fun u => hV1 (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
          fun u => hV2 (Finset.mem_image_of_mem _ (Finset.mem_univ u)), h1, h2, hnd⟩
      · refine ⟨(.inr (e1, true), .inr (e2, false)), Finset.mem_product.mpr ⟨
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he1, Finset.mem_univ _⟩)),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he2, Finset.mem_univ _⟩))⟩,
          f1, f2, fun i => by fin_cases i <;> simp [h1_0, h1_1], fun i => by fin_cases i <;> simp [h2_0, h2_1],
          fun u => hV1 (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
          fun u => hV2 (Finset.mem_image_of_mem _ (Finset.mem_univ u)), h1, h2, hnd⟩
      · refine ⟨(.inr (e1, false), .inr (e2, true)), Finset.mem_product.mpr ⟨
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he1, Finset.mem_univ _⟩)),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he2, Finset.mem_univ _⟩))⟩,
          f1, f2, fun i => by fin_cases i <;> simp [h1_0, h1_1], fun i => by fin_cases i <;> simp [h2_0, h2_1],
          fun u => hV1 (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
          fun u => hV2 (Finset.mem_image_of_mem _ (Finset.mem_univ u)), h1, h2, hnd⟩
      · refine ⟨(.inr (e1, false), .inr (e2, false)), Finset.mem_product.mpr ⟨
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he1, Finset.mem_univ _⟩)),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he2, Finset.mem_univ _⟩))⟩,
          f1, f2, fun i => by fin_cases i <;> simp [h1_0, h1_1], fun i => by fin_cases i <;> simp [h2_0, h2_1],
          fun u => hV1 (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
          fun u => hV2 (Finset.mem_image_of_mem _ (Finset.mem_univ u)), h1, h2, hnd⟩
  calc bernoulliProb cfg.Erem p (cfg.PureOvPair r1 r2)
      ≤ bernoulliProb cfg.Erem p (fun S' => ∃ q ∈ Targ ×ˢ Targ, EvPair q.1 q.2 S') :=
        bernoulliProb_mono cfg.Erem hp0 hp1 hcov
    _ ≤ ∑ q ∈ Targ ×ˢ Targ, bernoulliProb cfg.Erem p (EvPair q.1 q.2) :=
        bernoulliProb_exists_le cfg.Erem hp0 hp1 (Targ ×ˢ Targ) _
    _ ≤ ∑ _q ∈ Targ ×ˢ Targ, ((2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) :=
        Finset.sum_le_sum hper_t
    _ = ((Targ ×ˢ Targ).card : ℝ) * ((2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ mu_pat ^ 2 * ((2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Finset.card_product, Nat.cast_mul, ← sq]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hTarg_card 2
    _ = mu_pat ^ 2 * (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by ring

/-- Pure forbidden copy event at block r. -/
private def WitnessCfg.PureAt {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (r : Fin (2 * m)) (S' : Finset (Sym2 (Fin n))) : Prop :=
  ∃ F V_int, cfg.IsForbCopy r F V_int ∧ F ⊆ S' ∧ V_int ⊆ cfg.Vrem

private lemma WitnessCfg.pureAt_increasing {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (r : Fin (2 * m)) : IsIncreasing (cfg.PureAt r) := by
  rintro S1 S2 h12 ⟨F, V_int, hF, hsub, hVr⟩
  exact ⟨F, V_int, hF, hsub.trans h12, hVr⟩

/-- Lemma 4: single-block pure forbidden copy probability bound via Harris lower bound. -/
private lemma prob_pure_single_le (hH3 : H3) {a b n m : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n)
    {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v} {P : TreePattern a n}
    {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (r : Fin (2 * m))
    (hp_half : (n : ℝ) ^ (-(a : ℝ) / (b : ℝ)) ≤ 1 / 2) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    let mu_pat : ℝ := ((P.forbH1.card + 2 * P.forbH0.card : ℕ) : ℝ)
    bernoulliProb cfg.Erem p (cfg.PureAt r) ≤ 1 - Real.exp (-2 * mu_pat) := by
  classical
  intro p mu_pat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn
  have hpure_sub_Erem : ∀ {r0 v0 : ℕ} (H : RootedGraph r0 v0) (f : Fin r0 ⊕ Fin v0 ↪ Fin n),
      (∀ u : Fin v0, f (.inr u) ∈ cfg.Vrem) → rootedCopyEdges H f ⊆ cfg.Erem := by
    intro r0 v0 H f hVr ed hed
    rcases Finset.mem_image.mp hed with ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ z1 z2 =>
      have hadj := H.graph.mem_edgeFinset.mp he
      have hoff : s(f z1, f z2) ∈ offDiagPairs n := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Sym2.isDiag_iff_proj_eq]
        intro h; exact H.graph.ne_of_adj hadj (f.injective h)
      have hex_Vr : ∃ w ∈ s(f z1, f z2), w ∈ cfg.Vrem := by
        cases z1 with
        | inr u => exact ⟨f (.inr u), by simp, hVr u⟩
        | inl i => cases z2 with
          | inr u => exact ⟨f (.inr u), by simp, hVr u⟩
          | inl j => exact (H.no_root_edge i j hadj).elim
      rcases hex_Vr with ⟨w, hwe, hwVr⟩
      have hw_notBase : w ∉ cfg.Vbase := (Finset.mem_sdiff.mp hwVr).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hoff, fun hall =>
        hw_notBase (Finset.mem_union_left _ (hall w hwe))⟩, fun hM =>
        hw_notBase (cfg.M_endpoints_in_Vbase hM hwe)⟩
  let F1c : Finset (Finset (Sym2 (Fin n))) :=
    P.forbH1.biUnion fun x =>
      ((Finset.univ : Finset (Fin 1 ⊕ Fin H1.v ↪ Fin n)).filter fun f =>
        f (.inl 0) = cfg.φ r (.inl x) ∧ (∀ u, f (.inr u) ∈ cfg.Vrem)).image (rootedCopyEdges H1.rooted)
  let F0t : Finset (Finset (Sym2 (Fin n))) :=
    P.forbH0.biUnion fun e0 =>
      ((Finset.univ : Finset (Fin 2 ⊕ Fin H0.v ↪ Fin n)).filter fun f =>
        f (.inl 0) = cfg.φ r (.inl e0.1) ∧
        f (.inl 1) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u) ∧
        (∀ u, f (.inr u) ∈ cfg.Vrem)).image (rootedCopyEdges H0.rooted)
  let F0f : Finset (Finset (Sym2 (Fin n))) :=
    P.forbH0.biUnion fun e0 =>
      ((Finset.univ : Finset (Fin 2 ⊕ Fin H0.v ↪ Fin n)).filter fun f =>
        f (.inl 1) = cfg.φ r (.inl e0.1) ∧
        f (.inl 0) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u) ∧
        (∀ u, f (.inr u) ∈ cfg.Vrem)).image (rootedCopyEdges H0.rooted)
  let Fset := F1c ∪ (F0t ∪ F0f)
  have hFset_sub : ∀ F ∈ Fset, F ⊆ cfg.Erem := by
    intro F hF
    rcases Finset.mem_union.mp hF with h1 | h0
    · rcases Finset.mem_biUnion.mp h1 with ⟨x, _, hf⟩
      rcases Finset.mem_image.mp hf with ⟨f, hfm, rfl⟩
      exact hpure_sub_Erem H1.rooted f (Finset.mem_filter.mp hfm).2.2
    · rcases Finset.mem_union.mp h0 with ht | hf
      · rcases Finset.mem_biUnion.mp ht with ⟨e0, _, hfm⟩
        rcases Finset.mem_image.mp hfm with ⟨f, hfm', rfl⟩
        exact hpure_sub_Erem H0.rooted f (Finset.mem_filter.mp hfm').2.2.2
      · rcases Finset.mem_biUnion.mp hf with ⟨e0, _, hfm⟩
        rcases Finset.mem_image.mp hfm with ⟨f, hfm', rfl⟩
        exact hpure_sub_Erem H0.rooted f (Finset.mem_filter.mp hfm').2.2.2
  have hH1_ec_pos : 1 ≤ H1.rooted.edgeCount :=
    Finset.card_pos.mpr ⟨s(.inl 0, .inr H1.special), H1.rooted.graph.mem_edgeFinset.mpr H1.root_adj_special⟩
  have hH0_ec_pos : 1 ≤ H0.rooted.edgeCount :=
    Finset.card_pos.mpr ⟨s(.inl 0, .inr H0.r1_nbr), H0.rooted.graph.mem_edgeFinset.mpr H0.r1_adj⟩
  have hFset_half : ∀ F ∈ Fset, p ^ F.card ≤ 1 / 2 := by
    intro F hF
    have hge1 : 1 ≤ F.card := by
      rcases Finset.mem_union.mp hF with h1 | h0
      · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hf⟩
        rcases Finset.mem_image.mp hf with ⟨f, _, rfl⟩
        rw [rootedCopyEdges, Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]
        exact hH1_ec_pos
      · rcases Finset.mem_union.mp h0 with ht | hf
        · rcases Finset.mem_biUnion.mp ht with ⟨_, _, hfm⟩
          rcases Finset.mem_image.mp hfm with ⟨f, _, rfl⟩
          rw [rootedCopyEdges, Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]
          exact hH0_ec_pos
        · rcases Finset.mem_biUnion.mp hf with ⟨_, _, hfm⟩
          rcases Finset.mem_image.mp hfm with ⟨f, _, rfl⟩
          rw [rootedCopyEdges, Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]
          exact hH0_ec_pos
    exact (pow_le_pow_of_le_one hp0 hp1 hge1).trans (by simpa [pow_one] using hp_half)
  have hp_e1 : (n : ℝ) ^ H1.v * p ^ H1.rooted.edgeCount = 1 := by
    dsimp only [p]
    rw [← Real.rpow_natCast (n : ℝ) H1.v, ← Real.rpow_natCast _ H1.rooted.edgeCount, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos]
    have h1 : (b : ℝ) * (H1.v : ℝ) = (a : ℝ) * (H1.rooted.edgeCount : ℝ) := by exact_mod_cast H1.balanced_eq
    have : (H1.v : ℝ) + (-(a : ℝ) / (b : ℝ)) * (H1.rooted.edgeCount : ℝ) = 0 := by field_simp [hb_pos.ne']; linarith
    rw [this, Real.rpow_zero]
  have hp_e0 : (n : ℝ) ^ H0.v * p ^ H0.rooted.edgeCount = 1 := by
    dsimp only [p]
    rw [← Real.rpow_natCast (n : ℝ) H0.v, ← Real.rpow_natCast _ H0.rooted.edgeCount, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos]
    have h1 : (b : ℝ) * (H0.v : ℝ) = (a : ℝ) * (H0.rooted.edgeCount : ℝ) := by exact_mod_cast H0.balanced_eq
    have : (H0.v : ℝ) + (-(a : ℝ) / (b : ℝ)) * (H0.rooted.edgeCount : ℝ) = 0 := by field_simp [hb_pos.ne']; linarith
    rw [this, Real.rpow_zero]
  have hsum1 : ∑ F ∈ F1c, p ^ F.card ≤ (P.forbH1.card : ℝ) := by
    have hcard : F1c.card ≤ P.forbH1.card * n ^ H1.v := by
      calc F1c.card ≤ ∑ x ∈ P.forbH1, (((Finset.univ : Finset (Fin 1 ⊕ Fin H1.v ↪ Fin n)).filter fun f =>
            f (.inl 0) = cfg.φ r (.inl x) ∧ (∀ u, f (.inr u) ∈ cfg.Vrem)).image (rootedCopyEdges H1.rooted)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ P.forbH1, n ^ H1.v := Finset.sum_le_sum fun x _ => Finset.card_image_le.trans (by
            let Sx := (Finset.univ : Finset (Fin 1 ⊕ Fin H1.v ↪ Fin n)).filter fun f =>
              f (.inl 0) = cfg.φ r (.inl x) ∧ (∀ u, f (.inr u) ∈ cfg.Vrem)
            have hc := card_rooted_ext_fixing_le (fun _ : Fin 1 => cfg.φ r (.inl x)) ∅ ∅ Sx fun f hf =>
              ⟨fun i => by rw [Subsingleton.elim i 0]; exact (Finset.mem_filter.mp hf).2.1,
               fun _ hu => (Finset.notMem_empty _ hu).elim⟩
            simpa [Sx] using hc)
        _ = P.forbH1.card * n ^ H1.v := by rw [Finset.sum_const, smul_eq_mul]
    calc ∑ F ∈ F1c, p ^ F.card
        = ∑ _F ∈ F1c, p ^ H1.rooted.edgeCount := Finset.sum_congr rfl fun F hF => by
            rcases Finset.mem_biUnion.mp hF with ⟨_, _, hf⟩
            rcases Finset.mem_image.mp hf with ⟨f, _, rfl⟩
            rw [rootedCopyEdges, Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]; rfl
      _ = (F1c.card : ℝ) * p ^ H1.rooted.edgeCount := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((P.forbH1.card : ℝ) * (n : ℝ) ^ H1.v) * p ^ H1.rooted.edgeCount :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hp0 _)
      _ = (P.forbH1.card : ℝ) * ((n : ℝ) ^ H1.v * p ^ H1.rooted.edgeCount) := by ring
      _ = (P.forbH1.card : ℝ) := by rw [hp_e1, mul_one]
  have hsum0t : ∑ F ∈ F0t, p ^ F.card ≤ (P.forbH0.card : ℝ) := by
    have hcard : F0t.card ≤ P.forbH0.card * n ^ H0.v := by
      calc F0t.card ≤ ∑ e0 ∈ P.forbH0, (((Finset.univ : Finset (Fin 2 ⊕ Fin H0.v ↪ Fin n)).filter fun f =>
            f (.inl 0) = cfg.φ r (.inl e0.1) ∧
            f (.inl 1) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u) ∧
            (∀ u, f (.inr u) ∈ cfg.Vrem)).image (rootedCopyEdges H0.rooted)).card := Finset.card_biUnion_le
        _ ≤ ∑ _e0 ∈ P.forbH0, n ^ H0.v := Finset.sum_le_sum fun e0 _ => Finset.card_image_le.trans (by
            let Se := (Finset.univ : Finset (Fin 2 ⊕ Fin H0.v ↪ Fin n)).filter fun f =>
              f (.inl 0) = cfg.φ r (.inl e0.1) ∧
              f (.inl 1) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u) ∧
              (∀ u, f (.inr u) ∈ cfg.Vrem)
            have hc := card_rooted_ext_fixing_le
              (fun i : Fin 2 => if i = 0 then cfg.φ r (.inl e0.1) else match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u)
              ∅ ∅ Se fun f hf =>
              ⟨fun i => by have hm := (Finset.mem_filter.mp hf).2; fin_cases i <;> simp [hm.1, hm.2.1],
               fun _ hu => (Finset.notMem_empty _ hu).elim⟩
            simpa [Se] using hc)
        _ = P.forbH0.card * n ^ H0.v := by rw [Finset.sum_const, smul_eq_mul]
    calc ∑ F ∈ F0t, p ^ F.card
        = ∑ _F ∈ F0t, p ^ H0.rooted.edgeCount := Finset.sum_congr rfl fun F hF => by
            rcases Finset.mem_biUnion.mp hF with ⟨_, _, hf⟩
            rcases Finset.mem_image.mp hf with ⟨f, _, rfl⟩
            rw [rootedCopyEdges, Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]; rfl
      _ = (F0t.card : ℝ) * p ^ H0.rooted.edgeCount := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((P.forbH0.card : ℝ) * (n : ℝ) ^ H0.v) * p ^ H0.rooted.edgeCount :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hp0 _)
      _ = (P.forbH0.card : ℝ) * ((n : ℝ) ^ H0.v * p ^ H0.rooted.edgeCount) := by ring
      _ = (P.forbH0.card : ℝ) := by rw [hp_e0, mul_one]
  have hsum0f : ∑ F ∈ F0f, p ^ F.card ≤ (P.forbH0.card : ℝ) := by
    have hcard : F0f.card ≤ P.forbH0.card * n ^ H0.v := by
      calc F0f.card ≤ ∑ e0 ∈ P.forbH0, (((Finset.univ : Finset (Fin 2 ⊕ Fin H0.v ↪ Fin n)).filter fun f =>
            f (.inl 1) = cfg.φ r (.inl e0.1) ∧
            f (.inl 0) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u) ∧
            (∀ u, f (.inr u) ∈ cfg.Vrem)).image (rootedCopyEdges H0.rooted)).card := Finset.card_biUnion_le
        _ ≤ ∑ _e0 ∈ P.forbH0, n ^ H0.v := Finset.sum_le_sum fun e0 _ => Finset.card_image_le.trans (by
            let Se := (Finset.univ : Finset (Fin 2 ⊕ Fin H0.v ↪ Fin n)).filter fun f =>
              f (.inl 1) = cfg.φ r (.inl e0.1) ∧
              f (.inl 0) = (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u) ∧
              (∀ u, f (.inr u) ∈ cfg.Vrem)
            have hc := card_rooted_ext_fixing_le
              (fun i : Fin 2 => if i = 0 then (match e0.2 with | .inl q => cfg.φ r (.inl q) | .inr u => u) else cfg.φ r (.inl e0.1))
              ∅ ∅ Se fun f hf =>
              ⟨fun i => by have hm := (Finset.mem_filter.mp hf).2; fin_cases i <;> simp [hm.1, hm.2.1],
               fun _ hu => (Finset.notMem_empty _ hu).elim⟩
            simpa [Se] using hc)
        _ = P.forbH0.card * n ^ H0.v := by rw [Finset.sum_const, smul_eq_mul]
    calc ∑ F ∈ F0f, p ^ F.card
        = ∑ _F ∈ F0f, p ^ H0.rooted.edgeCount := Finset.sum_congr rfl fun F hF => by
            rcases Finset.mem_biUnion.mp hF with ⟨_, _, hf⟩
            rcases Finset.mem_image.mp hf with ⟨f, _, rfl⟩
            rw [rootedCopyEdges, Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]; rfl
      _ = (F0f.card : ℝ) * p ^ H0.rooted.edgeCount := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((P.forbH0.card : ℝ) * (n : ℝ) ^ H0.v) * p ^ H0.rooted.edgeCount :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hp0 _)
      _ = (P.forbH0.card : ℝ) * ((n : ℝ) ^ H0.v * p ^ H0.rooted.edgeCount) := by ring
      _ = (P.forbH0.card : ℝ) := by rw [hp_e0, mul_one]
  have hsum_tot : ∑ F ∈ Fset, p ^ F.card ≤ mu_pat := by
    have hnn : ∀ F : Finset (Sym2 (Fin n)), 0 ≤ p ^ F.card := fun _ => pow_nonneg hp0 _
    have hsum_u : ∀ s t : Finset (Finset (Sym2 (Fin n))),
        ∑ F ∈ s ∪ t, p ^ F.card ≤ (∑ F ∈ s, p ^ F.card) + (∑ F ∈ t, p ^ F.card) := fun s t => by
      have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun F => p ^ F.card)
      have h0 : 0 ≤ ∑ F ∈ s ∩ t, p ^ F.card := Finset.sum_nonneg fun F _ => hnn F
      linarith
    have h1 := hsum_u F1c (F0t ∪ F0f)
    have h2 := hsum_u F0t F0f
    have hmu_eq : mu_pat = (P.forbH1.card : ℝ) + (P.forbH0.card : ℝ) + (P.forbH0.card : ℝ) := by
      dsimp only [mu_pat]; push_cast; ring
    linarith
  have hlow := bernoulliProb_no_copy_lower hH3 cfg.Erem hp0 hp1 Fset hFset_sub hFset_half hsum_tot
  have hno_imp : bernoulliProb cfg.Erem p (fun S' => ∀ F ∈ Fset, ¬F ⊆ S') ≤
      bernoulliProb cfg.Erem p (fun S' => ¬cfg.PureAt r S') := by
    refine bernoulliProb_mono cfg.Erem hp0 hp1 fun S' _ hall ⟨F, V_int, hF, hsub, hVr⟩ => ?_
    have hFin : F ∈ Fset := by
      rcases hF with ⟨f, ⟨x, hx, h0, _⟩, rfl, rfl⟩ | ⟨f, ⟨e0, he0, hrt⟩, rfl, rfl⟩
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨f,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun u => hVr (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩, rfl⟩⟩)
      · rcases hrt with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e0, he0, Finset.mem_image.mpr ⟨f,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, fun u => hVr (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩, rfl⟩⟩))
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e0, he0, Finset.mem_image.mpr ⟨f,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h0, fun u => hVr (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩, rfl⟩⟩))
    exact hall F hFin hsub
  have hcompl := bernoulliProb_compl cfg.Erem p (cfg.PureAt r)
  linarith

/-- The 5 bad events in the Step 3 deterministic decomposition of AllDirty. -/
private def WitnessCfg.BadCore {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (k_sf : ℕ) (S' : Finset (Sym2 (Fin n))) : Prop :=
  let E0 := max H1.rooted.edgeCount H0.rooted.edgeCount
  ∃ C : Finset (Sym2 (Fin n)), C ⊆ cfg.Erem ∧ 1 ≤ C.card ∧ C.card ≤ E0 ∧ C ⊆ S' ∧
    ∃ J ⊆ cfg.Im, J.card = k_sf - 2 * E0 ∧
      (∀ r ∈ J, ∀ ed ∈ C, ∀ w ∈ ed, w ∉ vertexBlock P.U (2 * m) r) ∧
      disjointOccFamily J (cfg.TaintAt (cfg.Vbase ∪ edgeVerts C) C) (S' \ C)

private def WitnessCfg.BadTaintDisj {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (k_sf : ℕ) (S' : Finset (Sym2 (Fin n))) : Prop :=
  ∃ J ⊆ cfg.Im, J.card = k_sf ∧ disjointOccFamily J (cfg.TaintAt cfg.Vbase ∅) S'

private def WitnessCfg.BadMultDisj {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (k_sf : ℕ) (S' : Finset (Sym2 (Fin n))) : Prop :=
  ∃ z ∈ cfg.Vrem, ∃ J ⊆ cfg.Im, J.card = k_sf ∧ disjointOccFamily J (cfg.PureHit z) S'

private def WitnessCfg.BadOvPairs {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (k_sf : ℕ) (S' : Finset (Sym2 (Fin n))) : Prop :=
  ∃ Q ⊆ cfg.Im ×ˢ cfg.Im, Q.card = k_sf ∧ (∀ q ∈ Q, q.1 ≠ q.2) ∧
    disjointOccFamily Q (fun q => cfg.PureOvPair q.1 q.2) S'

private def WitnessCfg.LargePureDisj {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (t_bad : ℕ) (S' : Finset (Sym2 (Fin n))) : Prop :=
  ∃ J ⊆ cfg.Im, J.card = m - t_bad ∧ disjointOccFamily J cfg.PureAt S'

/-- Helper: every edge of a forbidden copy has at least one interior vertex, and its size is ≤ E0. -/
private lemma WitnessCfg.forbCopy_props {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    {r : Fin (2 * m)} {F : Finset (Sym2 (Fin n))} {V_int : Finset (Fin n)}
    (hF : cfg.IsForbCopy r F V_int) :
    F.card ≤ max H1.rooted.edgeCount H0.rooted.edgeCount ∧
    V_int.card ≤ max H1.v H0.v ∧
    (∀ ed ∈ F, ∃ w ∈ ed, w ∈ V_int) := by
  rcases hF with ⟨f, _, rfl, rfl⟩ | ⟨f, _, rfl, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [rootedCopyEdges, Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]
      exact le_max_left _ _
    · rw [Finset.card_image_of_injective _ (fun u1 u2 h => Sum.inr.inj (f.injective h)),
          Finset.card_univ, Fintype.card_fin]
      exact le_max_left _ _
    · intro ed hed; rcases Finset.mem_image.mp hed with ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ z1 z2 =>
        have hadj := H1.rooted.graph.mem_edgeFinset.mp he
        cases z1 with
        | inr u => exact ⟨f (.inr u), by simp, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
        | inl i => cases z2 with
          | inr u => exact ⟨f (.inr u), by simp, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
          | inl j => exact (H1.rooted.no_root_edge i j hadj).elim
  · refine ⟨?_, ?_, ?_⟩
    · rw [rootedCopyEdges, Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]
      exact le_max_right _ _
    · rw [Finset.card_image_of_injective _ (fun u1 u2 h => Sum.inr.inj (f.injective h)),
          Finset.card_univ, Fintype.card_fin]
      exact le_max_right _ _
    · intro ed hed; rcases Finset.mem_image.mp hed with ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ z1 z2 =>
        have hadj := H0.rooted.graph.mem_edgeFinset.mp he
        cases z1 with
        | inr u => exact ⟨f (.inr u), by simp, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
        | inl i => cases z2 with
          | inr u => exact ⟨f (.inr u), by simp, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
          | inl j => exact (H0.rooted.no_root_edge i j hadj).elim

/-- Helper: pure copies with disjoint interior vertex sets have disjoint edge sets. -/
private lemma WitnessCfg.pure_disj_edges_of_disj_int {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    {r1 r2 : Fin (2 * m)} {F1 V1 F2 V2 : Finset (Sym2 (Fin n)) × Finset (Fin n) → Prop} :
    True := trivial

private lemma WitnessCfg.pure_edge_disjoint {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    {r1 r2 : Fin (2 * m)} (hr1 : r1 ∈ cfg.Im) (hr2 : r2 ∈ cfg.Im)
    {F1 F2 : Finset (Sym2 (Fin n))} {V1 V2 : Finset (Fin n)}
    (hF1 : cfg.IsForbCopy r1 F1 V1) (hF2 : cfg.IsForbCopy r2 F2 V2)
    (hV1 : V1 ⊆ cfg.Vrem) (hdisjV : Disjoint V1 V2) :
    Disjoint F1 F2 := by
  refine Finset.disjoint_left.mpr fun ed hed1 hed2 => ?_
  rcases (cfg.forbCopy_props hF1).2.2 ed hed1 with ⟨w, hwe, hw1⟩
  have hw_not_base : w ∉ cfg.Vbase := (Finset.mem_sdiff.mp (hV1 hw1)).2
  have hw2 : w ∈ V2 := by
    rcases hF2 with ⟨f, ⟨x, _, h0, _⟩, rfl, rfl⟩ | ⟨f, ⟨e0, he0, hrt⟩, rfl, rfl⟩
    · rcases Finset.mem_image.mp hed2 with ⟨e, _, rfl⟩
      rcases Sym2.mem_map.mp hwe with ⟨z, _, rfl⟩
      cases z with
      | inr u => exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      | inl i =>
        exfalso; rw [Subsingleton.elim i 0, h0] at hw_not_base
        exact hw_not_base (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r2, hr2,
          Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl x : OmegaV H1 H0 P))⟩))
    · rcases Finset.mem_image.mp hed2 with ⟨e, _, rfl⟩
      rcases Sym2.mem_map.mp hwe with ⟨z, _, rfl⟩
      cases z with
      | inr u => exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      | inl i =>
        exfalso
        have hbase_root : ∀ (z0 : Fin (P.numRoot + P.numChild) ⊕ Fin n),
            (∀ u, z0 = .inr u → u ∈ P.U) →
            (match z0 with | .inl q => cfg.φ r2 (.inl q) | .inr u => u) ∈ cfg.Vbase := by
          intro z0 hz0; cases z0 with
          | inl q => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r2, hr2, Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl q : OmegaV H1 H0 P))⟩)
          | inr u => exact Finset.mem_union_left _ (hz0 u rfl)
        have h1_in : cfg.φ r2 (.inl e0.1) ∈ cfg.Vbase :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r2, hr2, Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl e0.1 : OmegaV H1 H0 P))⟩)
        have h2_in : (match e0.2 with | .inl q => cfg.φ r2 (.inl q) | .inr u => u) ∈ cfg.Vbase :=
          hbase_root e0.2 (P.forbH0_in_U e0 he0)
        rcases hrt with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · fin_cases i
          · exact hw_not_base (by change f (.inl 0) ∈ _; rw [h0]; exact h1_in)
          · exact hw_not_base (by change f (.inl 1) ∈ _; rw [h1]; exact h2_in)
        · fin_cases i
          · exact hw_not_base (by change f (.inl 0) ∈ _; rw [h0]; exact h2_in)
          · exact hw_not_base (by change f (.inl 1) ∈ _; rw [h1]; exact h1_in)
  exact Finset.disjoint_left.mp hdisjV hw1 hw2

/-- Sunflower helper on a large subset of blocks R_sub ⊆ cfg.Im with forbidden copies:
either BadCore holds, or there exist k_sf blocks in R_sub whose S'-edge-sets are pairwise disjoint. -/
private lemma WitnessCfg.sunflower_on_blocks (hH3 : H3) {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    (hIso : GraphIso H1 H0)
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    {S' : Finset (Sym2 (Fin n))} (hS'_sub : S' ⊆ cfg.Erem)
    (k_sf : ℕ) (hk_ge : 2 * max H1.rooted.edgeCount H0.rooted.edgeCount + 2 ≤ k_sf)
    (R_sub : Finset (Fin (2 * m))) (hR_sub : R_sub ⊆ cfg.Im)
    (Fof : Fin (2 * m) → Finset (Sym2 (Fin n))) (Vof : Fin (2 * m) → Finset (Fin n))
    (hforb : ∀ r ∈ R_sub, cfg.IsForbCopy r (Fof r) (Vof r) ∧ Fof r ⊆ E_U ∪ cfg.M ∪ S')
    (hbig : (2 * max H1.rooted.edgeCount H0.rooted.edgeCount) *
      (Nat.factorial (max H1.rooted.edgeCount H0.rooted.edgeCount) *
        (k_sf - 1) ^ (max H1.rooted.edgeCount H0.rooted.edgeCount) + 1) < R_sub.card) :
    cfg.BadCore k_sf S' ∨
      ∃ J ⊆ R_sub, J.card = k_sf ∧
        (J : Set (Fin (2 * m))).PairwiseDisjoint (fun r => Fof r ∩ S') := by
  classical
  set E0 := max H1.rooted.edgeCount H0.rooted.edgeCount
  have hE0_pos : 1 ≤ E0 := by
    have hmem : s(Sum.inl (0 : Fin 1), Sum.inr H1.special) ∈ H1.rooted.graph.edgeFinset :=
      H1.rooted.graph.mem_edgeFinset.mpr H1.root_adj_special
    exact le_trans (Finset.card_pos.mpr ⟨_, hmem⟩) (le_max_left _ _)
  let Aof : Fin (2 * m) → Finset (Sym2 (Fin n)) := fun r => Fof r ∩ S'
  let Img := R_sub.image Aof
  -- Multiplicity of r ↦ Aof r is ≤ 2 * E0 because Aof r hits vertexBlock r!
  have hfib_le : ∀ A ∈ Img, (R_sub.filter fun r => Aof r = A).card ≤ 2 * E0 := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨r0, hr0, rfl⟩
    have hA_card : (Aof r0).card ≤ E0 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (cfg.forbCopy_props (hforb r0 hr0).1).1
    have hhit : ∀ r ∈ R_sub.filter (fun r => Aof r = Aof r0),
        ∃ w ∈ edgeVerts (Aof r0), w ∈ vertexBlock P.U (2 * m) r := by
      intro r hr
      have ⟨hrR, heq⟩ := Finset.mem_filter.mp hr
      rcases cfg.forb_hits_Erem hIso hEU_in_U (hR_sub hrR) (hforb r hrR).1 (hforb r hrR).2 with ⟨ed, hed, w, hwe, hwB⟩
      have hed0 : ed ∈ Aof r0 := heq ▸ hed
      exact ⟨w, mem_edgeVerts.mpr ⟨ed, hed0, hwe⟩, hwB⟩
    have hle_ev : (R_sub.filter fun r => Aof r = Aof r0).card ≤ (edgeVerts (Aof r0)).card := by
      refine Finset.card_le_card_of_injOn (fun r => if hr : r ∈ R_sub.filter (fun r => Aof r = Aof r0)
        then Classical.choose (hhit r hr) else Classical.choose (hhit r0 (Finset.mem_filter.mpr ⟨hr0, rfl⟩))) ?_ ?_
      · intro r hr; dsimp only; rw [dif_pos (Finset.mem_coe.mp hr)]
        exact (Classical.choose_spec (hhit r (Finset.mem_coe.mp hr))).1
      · intro r1 h1 r2 h2 heq
        dsimp only at heq; rw [dif_pos (Finset.mem_coe.mp h1), dif_pos (Finset.mem_coe.mp h2)] at heq
        by_contra hne
        have hw1 := (Classical.choose_spec (hhit r1 (Finset.mem_coe.mp h1))).2
        have hw2 := (Classical.choose_spec (hhit r2 (Finset.mem_coe.mp h2))).2
        rw [heq] at hw1
        exact Finset.disjoint_left.mp (vertexBlock_disjoint P.U (2 * m) hne) hw1 hw2
    exact hle_ev.trans ((card_edgeVerts_le (Aof r0)).trans (Nat.mul_le_mul_left 2 hA_card))
  have hImg_gt : Nat.factorial E0 * (k_sf - 1) ^ E0 < Img.card := by
    have hR_le : R_sub.card ≤ Img.card * (2 * E0) := by
      have hcov : R_sub ⊆ Img.biUnion fun A => R_sub.filter fun r => Aof r = A := fun r hr =>
        Finset.mem_biUnion.mpr ⟨Aof r, Finset.mem_image_of_mem _ hr, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
      calc R_sub.card ≤ (Img.biUnion fun A => R_sub.filter fun r => Aof r = A).card := Finset.card_le_card hcov
        _ ≤ ∑ A ∈ Img, (R_sub.filter fun r => Aof r = A).card := Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ Img, (2 * E0) := Finset.sum_le_sum hfib_le
        _ = Img.card * (2 * E0) := by rw [Finset.sum_const, smul_eq_mul]
    have h1 : (2 * E0) * (Nat.factorial E0 * (k_sf - 1) ^ E0 + 1) < (2 * E0) * Img.card := by
      rw [mul_comm (2 * E0) Img.card]; exact lt_of_lt_of_le hbig hR_le
    have h2 : Nat.factorial E0 * (k_sf - 1) ^ E0 + 1 < Img.card := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hImg_sz : ∀ A ∈ Img, A.card ≤ E0 := fun A hA => by
    rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
    exact (Finset.card_le_card Finset.inter_subset_left).trans (cfg.forbCopy_props (hforb r hr).1).1
  rcases erdos_rado_sunflower hH3 E0 k_sf (by omega) Img hImg_sz hImg_gt with
    ⟨C, S_sf, hS_sub, hS_card, hC_in_S, hS_disj⟩
  -- Pick one block rOf A ∈ R_sub per A ∈ S_sf
  have hpick : ∀ A ∈ S_sf, ∃ r ∈ R_sub, Aof r = A := fun A hA => Finset.mem_image.mp (hS_sub hA)
  let rOf : Finset (Sym2 (Fin n)) → Fin (2 * m) := fun A =>
    if hA : A ∈ S_sf then Classical.choose (hpick A hA)
    else Classical.choose (Finset.card_pos.mp (by omega : 0 < R_sub.card))
  have hrOf_mem : ∀ A ∈ S_sf, rOf A ∈ R_sub := fun A hA => by
    dsimp only [rOf]; rw [dif_pos hA]; exact (Classical.choose_spec (hpick A hA)).1
  have hrOf_eq : ∀ A ∈ S_sf, Aof (rOf A) = A := fun A hA => by
    dsimp only [rOf]; rw [dif_pos hA]; exact (Classical.choose_spec (hpick A hA)).2
  have hrOf_inj : Set.InjOn rOf (S_sf : Set (Finset (Sym2 (Fin n)))) := fun A1 h1 A2 h2 heq => by
    rw [← hrOf_eq A1 h1, ← hrOf_eq A2 h2, heq]
  let J0 := S_sf.image rOf
  have hJ0_sub : J0 ⊆ R_sub := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨A, hA, rfl⟩; exact hrOf_mem A hA
  have hJ0_card : J0.card = k_sf := by rw [Finset.card_image_of_injOn hrOf_inj, hS_card]
  by_cases hCe : C = ∅
  · right
    refine ⟨J0, hJ0_sub, hJ0_card, ?_⟩
    intro r1 h1 r2 h2 hne
    rcases Finset.mem_image.mp h1 with ⟨A1, hA1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨A2, hA2, rfl⟩
    have hAne : A1 ≠ A2 := fun h => hne (by rw [h])
    have hd := hS_disj A1 hA1 A2 hA2 hAne
    rw [hCe, Finset.sdiff_empty, Finset.sdiff_empty] at hd
    change Disjoint (Aof (rOf A1)) (Aof (rOf A2))
    rw [hrOf_eq A1 hA1, hrOf_eq A2 hA2]; exact hd
  · left
    have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCe
    rcases Finset.card_pos.mp (by omega : 0 < S_sf.card) with ⟨A0, hA0⟩
    have hC_sub_S' : C ⊆ S' := (hC_in_S A0 hA0).trans (by
      rcases Finset.mem_image.mp (hS_sub hA0) with ⟨r0, _, rfl⟩; exact Finset.inter_subset_right)
    have hC_sub_Erem : C ⊆ cfg.Erem := hC_sub_S'.trans hS'_sub
    have hC_card_ge : 1 ≤ C.card := Finset.card_pos.mpr hCne
    have hC_card_le : C.card ≤ E0 := (Finset.card_le_card (hC_in_S A0 hA0)).trans (hImg_sz A0 (hS_sub hA0))
    let Jhit := J0.filter fun r => ∃ ed ∈ C, ∃ w ∈ ed, w ∈ vertexBlock P.U (2 * m) r
    have hJhit_le : Jhit.card ≤ 2 * E0 := by
      have hhex : ∀ r ∈ Jhit, ∃ w ∈ edgeVerts C, w ∈ vertexBlock P.U (2 * m) r := fun r hr => by
        rcases (Finset.mem_filter.mp hr).2 with ⟨ed, hedC, w, hwe, hwB⟩
        exact ⟨w, mem_edgeVerts.mpr ⟨ed, hedC, hwe⟩, hwB⟩
      have hle_ev : Jhit.card ≤ (edgeVerts C).card := by
        by_cases hjne : Jhit.Nonempty
        · rcases hjne with ⟨r_def, hr_def⟩
          refine Finset.card_le_card_of_injOn (fun r => if hr : r ∈ Jhit
            then Classical.choose (hhex r hr) else Classical.choose (hhex r_def hr_def)) ?_ ?_
          · intro r hr; dsimp only; rw [dif_pos (Finset.mem_coe.mp hr)]
            exact (Classical.choose_spec (hhex r (Finset.mem_coe.mp hr))).1
          · intro r1 h1 r2 h2 heq; dsimp only at heq
            rw [dif_pos (Finset.mem_coe.mp h1), dif_pos (Finset.mem_coe.mp h2)] at heq
            by_contra hne
            have hw1 := (Classical.choose_spec (hhex r1 (Finset.mem_coe.mp h1))).2
            have hw2 := (Classical.choose_spec (hhex r2 (Finset.mem_coe.mp h2))).2
            rw [heq] at hw1
            exact Finset.disjoint_left.mp (vertexBlock_disjoint P.U (2 * m) hne) hw1 hw2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hjne]; simp
      exact hle_ev.trans ((card_edgeVerts_le C).trans (Nat.mul_le_mul_left 2 hC_card_le))
    have hrem_ge : k_sf - 2 * E0 ≤ (J0 \ Jhit).card := by
      have h1 : (Jhit ∩ J0).card = Jhit.card := by
        rw [Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
      have h2 : (J0 \ Jhit).card = J0.card - (Jhit ∩ J0).card := Finset.card_sdiff
      have hhk : 2 * E0 + 2 ≤ k_sf := hk_ge
      rw [h2, h1, hJ0_card]; omega
    obtain ⟨J, hJ_sub_diff, hJ_card⟩ := Finset.exists_subset_card_eq hrem_ge
    refine ⟨C, hC_sub_Erem, hC_card_ge, hC_card_le, hC_sub_S', J,
      hJ_sub_diff.trans (Finset.sdiff_subset.trans (hJ0_sub.trans hR_sub)), hJ_card, ?_, ?_⟩
    · intro r hr ed hedC w hwe hwB
      have hnot := (Finset.mem_sdiff.mp (hJ_sub_diff hr)).2
      exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hJ_sub_diff hr)).1, ed, hedC, w, hwe, hwB⟩)
    · refine ⟨fun r => Aof r \ C, ?_, ?_, ?_⟩
      · intro r1 h1 r2 h2 hne
        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp (hJ_sub_diff h1)).1 with ⟨A1, hA1, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp (hJ_sub_diff h2)).1 with ⟨A2, hA2, rfl⟩
        have hAne : A1 ≠ A2 := fun h => hne (by rw [h])
        change Disjoint (Aof (rOf A1) \ C) (Aof (rOf A2) \ C)
        rw [hrOf_eq A1 hA1, hrOf_eq A2 hA2]
        exact hS_disj A1 hA1 A2 hA2 hAne
      · intro r _ ed hed
        rcases Finset.mem_sdiff.mp hed with ⟨hedA, hnotC⟩
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hedA).2, hnotC⟩
      · intro r hr
        have hrJ0 := (Finset.mem_sdiff.mp (hJ_sub_diff hr)).1
        have hrR := hJ0_sub hrJ0
        rcases Finset.mem_image.mp hrJ0 with ⟨A, hA, rfl⟩
        have hC_sub_A : C ⊆ Aof (rOf A) := by rw [hrOf_eq A hA]; exact hC_in_S A hA
        refine ⟨Fof (rOf A), Vof (rOf A), (hforb (rOf A) hrR).1, ?_, ?_⟩
        · intro ed hed
          rcases Finset.mem_union.mp ((hforb (rOf A) hrR).2 hed) with hUM | hS
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hUM)
          · by_cases hC : ed ∈ C
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hC)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hed, hS⟩, hC⟩)
        · rcases hCne with ⟨edC, hedC⟩
          have hedF : edC ∈ Fof (rOf A) := (Finset.mem_inter.mp (hC_sub_A hedC)).1
          rcases (cfg.forbCopy_props (hforb (rOf A) hrR).1).2.2 edC hedF with ⟨w, hwe, hwV⟩
          exact ⟨w, hwV, Finset.mem_union_right _ (mem_edgeVerts.mpr ⟨edC, hedC, hwe⟩)⟩

/-- Lemma 5: deterministic decomposition of AllDirty into 5 structured events. -/
private lemma allDirty_decomp (hH3 : H3) {a b n m : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    (hIso : GraphIso H1 H0)
    {P : TreePattern a n} {E_U : Finset (Sym2 (Fin n))} (cfg : WitnessCfg H1 H0 P E_U m)
    (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (k_sf : ℕ) (hk_ge : 2 * max H1.rooted.edgeCount H0.rooted.edgeCount + 2 ≤ k_sf)
    (t_sf t_bad : ℕ)
    (ht_sf : t_sf = (2 * max H1.rooted.edgeCount H0.rooted.edgeCount) *
      (Nat.factorial (max H1.rooted.edgeCount H0.rooted.edgeCount) *
        (k_sf - 1) ^ (max H1.rooted.edgeCount H0.rooted.edgeCount) + 1))
    (ht_bad : t_bad = t_sf + k_sf * (2 * max H1.v H0.v * t_sf))
    (ht_le : t_bad ≤ m)
    {S' : Finset (Sym2 (Fin n))} (hS'_sub : S' ⊆ cfg.Erem)
    (hDirty : ∀ r ∈ cfg.Im, ¬(ForbH1At H1 H0 P (mkGraph (E_U ∪ (cfg.M ∪ S'))) (cfg.φ r) ∧
                              ForbH0At H1 H0 P (mkGraph (E_U ∪ (cfg.M ∪ S'))) (cfg.φ r))) :
    cfg.BadCore k_sf S' ∨ cfg.BadTaintDisj k_sf S' ∨ cfg.BadMultDisj k_sf S' ∨
      cfg.BadOvPairs k_sf S' ∨ cfg.LargePureDisj t_bad S' := by
  classical
  set E0 := max H1.rooted.edgeCount H0.rooted.edgeCount
  set v_max := max H1.v H0.v
  have hex : ∀ r ∈ cfg.Im, ∃ p : Finset (Sym2 (Fin n)) × Finset (Fin n),
      cfg.IsForbCopy r p.1 p.2 ∧ p.1 ⊆ E_U ∪ cfg.M ∪ S' := fun r hr => by
    rcases cfg.forb_of_dirty (hDirty r hr) with ⟨F, V, h1, h2⟩; exact ⟨(F, V), h1, h2⟩
  let Fof : Fin (2 * m) → Finset (Sym2 (Fin n)) := fun r =>
    if hr : r ∈ cfg.Im then (Classical.choose (hex r hr)).1 else ∅
  let Vof : Fin (2 * m) → Finset (Fin n) := fun r =>
    if hr : r ∈ cfg.Im then (Classical.choose (hex r hr)).2 else ∅
  have hFV : ∀ r ∈ cfg.Im, cfg.IsForbCopy r (Fof r) (Vof r) ∧ Fof r ⊆ E_U ∪ cfg.M ∪ S' := fun r hr => by
    simp only [Fof, Vof, dif_pos hr]; exact Classical.choose_spec (hex r hr)
  let Im_taint := cfg.Im.filter fun r => ∃ w ∈ Vof r, w ∈ cfg.Vbase
  let Im_pure := cfg.Im \ Im_taint
  have hpure_V : ∀ r ∈ Im_pure, Vof r ⊆ cfg.Vrem := fun r hr w hw => by
    have ⟨hrI, hnotT⟩ := Finset.mem_sdiff.mp hr
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwB => ?_⟩
    exact hnotT (Finset.mem_filter.mpr ⟨hrI, w, hw, hwB⟩)
  have hpure_F : ∀ r ∈ Im_pure, Fof r ⊆ S' := fun r hr ed hed => by
    have hrI := (Finset.mem_sdiff.mp hr).1
    rcases Finset.mem_union.mp ((hFV r hrI).2 hed) with hUM | hS
    · exfalso
      rcases (cfg.forbCopy_props (hFV r hrI).1).2.2 ed hed with ⟨w, hwe, hwV⟩
      have hw_notB := (Finset.mem_sdiff.mp (hpure_V r hr hwV)).2
      rcases Finset.mem_union.mp hUM with hU | hM
      · exact hw_notB (Finset.mem_union_left _ (hEU_in_U ed hU w hwe))
      · exact hw_notB (cfg.M_endpoints_in_Vbase hM hwe)
    · exact hS
  -- Branch 1: too many tainted blocks
  by_cases htaint_big : t_sf < Im_taint.card
  · rcases cfg.sunflower_on_blocks hH3 hIso hEU_in_U hS'_sub k_sf hk_ge Im_taint (Finset.filter_subset _ _) Fof Vof
        (fun r hr => hFV r (Finset.mem_filter.mp hr).1) (by rw [← ht_sf]; exact htaint_big) with
      hcore | ⟨J, hJsub, hJcard, hJpd⟩
    · exact Or.inl hcore
    · right; left
      refine ⟨J, hJsub.trans (Finset.filter_subset _ _), hJcard, fun r => Fof r ∩ S', hJpd,
        fun _ _ => Finset.inter_subset_right, fun r hr => ?_⟩
      have hrT := hJsub hr
      have hrI := (Finset.mem_filter.mp hrT).1
      refine ⟨Fof r, Vof r, (hFV r hrI).1, ?_, (Finset.mem_filter.mp hrT).2⟩
      intro ed hed
      rcases Finset.mem_union.mp ((hFV r hrI).2 hed) with hUM | hS
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hUM)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hed, hS⟩)
  -- Otherwise |Im_taint| ≤ t_sf
  push Not at htaint_big
  have hpure_card : m - t_sf ≤ Im_pure.card := by
    have h1 : (Im_taint ∩ cfg.Im).card = Im_taint.card := by
      rw [Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    have h2 : Im_pure.card = cfg.Im.card - (Im_taint ∩ cfg.Im).card := Finset.card_sdiff
    rw [h2, h1, cfg.hIm_card]; omega
  -- Branch 2: some vertex z ∈ Vrem is hit by > t_sf pure copies
  by_cases hmult : ∃ z ∈ cfg.Vrem, t_sf < (Im_pure.filter fun r => z ∈ Vof r).card
  · rcases hmult with ⟨z, hzVr, hz_big⟩
    let Hz := Im_pure.filter fun r => z ∈ Vof r
    rcases cfg.sunflower_on_blocks hH3 hIso hEU_in_U hS'_sub k_sf hk_ge Hz
        ((Finset.filter_subset _ _).trans Finset.sdiff_subset) Fof Vof
        (fun r hr => hFV r (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1)
        (by rw [← ht_sf]; exact hz_big) with
      hcore | ⟨J, hJsub, hJcard, hJpd⟩
    · exact Or.inl hcore
    · right; right; left
      refine ⟨z, hzVr, J, hJsub.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset), hJcard,
        fun r => Fof r ∩ S', hJpd, fun _ _ => Finset.inter_subset_right, fun r hr => ?_⟩
      have hrHz := hJsub hr
      have hrP := (Finset.mem_filter.mp hrHz).1
      have hrI := (Finset.mem_sdiff.mp hrP).1
      have hFeq : Fof r ∩ S' = Fof r := Finset.inter_eq_left.mpr (hpure_F r hrP)
      exact ⟨Fof r, Vof r, (hFV r hrI).1, by dsimp only; rw [hFeq], hpure_V r hrP, (Finset.mem_filter.mp hrHz).2⟩
  -- Otherwise every z ∈ Vrem is hit by ≤ t_sf pure copies
  push Not at hmult
  -- Branch 3: maximal collection of vertex-disjoint overlapping pure pairs
  let ovPairs := (Im_pure ×ˢ Im_pure).filter fun q => q.1 ≠ q.2 ∧ ¬Disjoint (Vof q.1) (Vof q.2)
  let Psets := ovPairs.image fun q => Vof q.1 ∪ Vof q.2
  rcases max_pairwise_disjoint_finset Psets with ⟨D, hDP, hDpd, hDmax⟩
  by_cases hDk : k_sf ≤ D.card
  · right; right; right; left
    obtain ⟨D0, hD0D, hD0c⟩ := Finset.exists_subset_card_eq hDk
    have hqex : ∀ U ∈ D0, ∃ q ∈ ovPairs, Vof q.1 ∪ Vof q.2 = U := fun U hU =>
      Finset.mem_image.mp (hDP (hD0D hU))
    have hD0_ne : D0.Nonempty := Finset.card_pos.mp (by omega)
    rcases hD0_ne with ⟨U0, hU0⟩
    let qOf : Finset (Fin n) → Fin (2 * m) × Fin (2 * m) := fun U =>
      if hU : U ∈ D0 then Classical.choose (hqex U hU) else Classical.choose (hqex U0 hU0)
    have hqOf_mem : ∀ U ∈ D0, qOf U ∈ ovPairs := fun U hU => by
      dsimp only [qOf]; rw [dif_pos hU]; exact (Classical.choose_spec (hqex U hU)).1
    have hqOf_eq : ∀ U ∈ D0, Vof (qOf U).1 ∪ Vof (qOf U).2 = U := fun U hU => by
      dsimp only [qOf]; rw [dif_pos hU]; exact (Classical.choose_spec (hqex U hU)).2
    have hqOf_inj : Set.InjOn qOf (D0 : Set (Finset (Fin n))) := fun U1 h1 U2 h2 heq => by
      rw [← hqOf_eq U1 h1, ← hqOf_eq U2 h2, heq]
    let Q := D0.image qOf
    have hQsub : Q ⊆ cfg.Im ×ˢ cfg.Im := fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨U, hU, rfl⟩
      have hqp := (Finset.mem_filter.mp (hqOf_mem U hU)).1
      rcases Finset.mem_product.mp hqp with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1⟩
    have hQcard : Q.card = k_sf := by rw [Finset.card_image_of_injOn hqOf_inj, hD0c]
    have hQne : ∀ q ∈ Q, q.1 ≠ q.2 := fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨U, hU, rfl⟩
      exact (Finset.mem_filter.mp (hqOf_mem U hU)).2.1
    refine ⟨Q, hQsub, hQcard, hQne, fun q => Fof q.1 ∪ Fof q.2, ?_, ?_, ?_⟩
    · intro q1 h1 q2 h2 hne
      rcases Finset.mem_image.mp h1 with ⟨U1, hU1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨U2, hU2, rfl⟩
      have hUne : U1 ≠ U2 := fun h => hne (by rw [h])
      have hdU := hDpd U1 (hD0D hU1) U2 (hD0D hU2) hUne
      rw [← hqOf_eq U1 hU1, ← hqOf_eq U2 hU2] at hdU
      have hq1p := Finset.mem_product.mp (Finset.mem_filter.mp (hqOf_mem U1 hU1)).1
      have hq2p := Finset.mem_product.mp (Finset.mem_filter.mp (hqOf_mem U2 hU2)).1
      have hd11 := cfg.pure_edge_disjoint (Finset.mem_sdiff.mp hq1p.1).1 (Finset.mem_sdiff.mp hq2p.1).1
        (hFV _ (Finset.mem_sdiff.mp hq1p.1).1).1 (hFV _ (Finset.mem_sdiff.mp hq2p.1).1).1
        (hpure_V _ hq1p.1) (Disjoint.mono Finset.subset_union_left Finset.subset_union_left hdU)
      have hd12 := cfg.pure_edge_disjoint (Finset.mem_sdiff.mp hq1p.1).1 (Finset.mem_sdiff.mp hq2p.2).1
        (hFV _ (Finset.mem_sdiff.mp hq1p.1).1).1 (hFV _ (Finset.mem_sdiff.mp hq2p.2).1).1
        (hpure_V _ hq1p.1) (Disjoint.mono Finset.subset_union_left Finset.subset_union_right hdU)
      have hd21 := cfg.pure_edge_disjoint (Finset.mem_sdiff.mp hq1p.2).1 (Finset.mem_sdiff.mp hq2p.1).1
        (hFV _ (Finset.mem_sdiff.mp hq1p.2).1).1 (hFV _ (Finset.mem_sdiff.mp hq2p.1).1).1
        (hpure_V _ hq1p.2) (Disjoint.mono Finset.subset_union_right Finset.subset_union_left hdU)
      have hd22 := cfg.pure_edge_disjoint (Finset.mem_sdiff.mp hq1p.2).1 (Finset.mem_sdiff.mp hq2p.2).1
        (hFV _ (Finset.mem_sdiff.mp hq1p.2).1).1 (hFV _ (Finset.mem_sdiff.mp hq2p.2).1).1
        (hpure_V _ hq1p.2) (Disjoint.mono Finset.subset_union_right Finset.subset_union_right hdU)
      exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hd11, hd12⟩,
        Finset.disjoint_union_right.mpr ⟨hd21, hd22⟩⟩
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨U, hU, rfl⟩
      have hqp := Finset.mem_product.mp (Finset.mem_filter.mp (hqOf_mem U hU)).1
      exact Finset.union_subset (hpure_F _ hqp.1) (hpure_F _ hqp.2)
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨U, hU, rfl⟩
      have hqm := Finset.mem_filter.mp (hqOf_mem U hU)
      have hqp := Finset.mem_product.mp hqm.1
      exact ⟨Fof _, Vof _, Fof _, Vof _,
        (hFV _ (Finset.mem_sdiff.mp hqp.1).1).1, (hFV _ (Finset.mem_sdiff.mp hqp.2).1).1,
        Finset.subset_union_left, Finset.subset_union_right,
        hpure_V _ hqp.1, hpure_V _ hqp.2, hqm.2.2⟩
  -- Branch 4: D.card < k_sf => large pairwise-disjoint pure family!
  · right; right; right; right
    push Not at hDk
    let Vcov := D.biUnion id
    have hVcov_sub : Vcov ⊆ cfg.Vrem := by
      refine Finset.biUnion_subset.mpr fun U hU => ?_
      rcases Finset.mem_image.mp (hDP hU) with ⟨q, hq, rfl⟩
      have hqp := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      exact Finset.union_subset (hpure_V _ hqp.1) (hpure_V _ hqp.2)
    have hVcov_card : Vcov.card ≤ k_sf * (2 * v_max) := by
      have hU_le : ∀ U ∈ D, U.card ≤ 2 * v_max := fun U hU => by
        rcases Finset.mem_image.mp (hDP hU) with ⟨q, hq, rfl⟩
        have hqp := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
        have h1 := (cfg.forbCopy_props (hFV _ (Finset.mem_sdiff.mp hqp.1).1).1).2.1
        have h2 := (cfg.forbCopy_props (hFV _ (Finset.mem_sdiff.mp hqp.2).1).1).2.1
        exact (Finset.card_union_le _ _).trans (by omega)
      calc Vcov.card ≤ ∑ U ∈ D, U.card := Finset.card_biUnion_le
        _ ≤ ∑ _U ∈ D, (2 * v_max) := Finset.sum_le_sum hU_le
        _ = D.card * (2 * v_max) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ k_sf * (2 * v_max) := Nat.mul_le_mul_right _ (by omega)
    let Im_killed := Im_pure.filter fun r => ¬Disjoint (Vof r) Vcov
    have hkilled_card : Im_killed.card ≤ k_sf * (2 * v_max * t_sf) := by
      have hcov : Im_killed ⊆ Vcov.biUnion fun z => Im_pure.filter fun r => z ∈ Vof r := fun r hr => by
        have ⟨hrP, hnd⟩ := Finset.mem_filter.mp hr
        rcases Finset.not_disjoint_iff.mp hnd with ⟨z, hzV, hzC⟩
        exact Finset.mem_biUnion.mpr ⟨z, hzC, Finset.mem_filter.mpr ⟨hrP, hzV⟩⟩
      calc Im_killed.card
          ≤ (Vcov.biUnion fun z => Im_pure.filter fun r => z ∈ Vof r).card := Finset.card_le_card hcov
        _ ≤ ∑ z ∈ Vcov, (Im_pure.filter fun r => z ∈ Vof r).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ Vcov, t_sf := Finset.sum_le_sum fun z hz => hmult z (hVcov_sub hz)
        _ = Vcov.card * t_sf := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (k_sf * (2 * v_max)) * t_sf := Nat.mul_le_mul_right _ hVcov_card
        _ = k_sf * (2 * v_max * t_sf) := by ring
    let Jclean := Im_pure \ Im_killed
    have hJclean_ge : m - t_bad ≤ Jclean.card := by
      have h1 : (Im_killed ∩ Im_pure).card = Im_killed.card := by
        rw [Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
      have h2 : Jclean.card = Im_pure.card - (Im_killed ∩ Im_pure).card := Finset.card_sdiff
      have htb' : t_bad = t_sf + k_sf * (2 * v_max * t_sf) := ht_bad
      rw [h2, h1]; omega
    obtain ⟨J, hJ_sub_cl, hJ_card⟩ := Finset.exists_subset_card_eq hJclean_ge
    refine ⟨J, hJ_sub_cl.trans (Finset.sdiff_subset.trans Finset.sdiff_subset), hJ_card, Fof, ?_, ?_, ?_⟩
    · intro r1 h1 r2 h2 hne
      have hr1 := Finset.mem_sdiff.mp (hJ_sub_cl h1)
      have hr2 := Finset.mem_sdiff.mp (hJ_sub_cl h2)
      have hdisjV : Disjoint (Vof r1) (Vof r2) := by
        by_contra hnd
        have hpair : (r1, r2) ∈ ovPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr1.1, hr2.1⟩, hne, hnd⟩
        have hUne : (Vof r1 ∪ Vof r2).Nonempty := by
          rcases Finset.not_disjoint_iff.mp hnd with ⟨w, hw1, _⟩
          exact ⟨w, Finset.mem_union_left _ hw1⟩
        rcases hDmax (Vof r1 ∪ Vof r2) (Finset.mem_image_of_mem _ hpair) hUne with ⟨U, hUD, hndU⟩
        rcases Finset.not_disjoint_iff.mp hndU with ⟨w, hw12, hwU⟩
        have hwCov : w ∈ Vcov := Finset.mem_biUnion.mpr ⟨U, hUD, hwU⟩
        rcases Finset.mem_union.mp hw12 with hw1 | hw2
        · exact hr1.2 (Finset.mem_filter.mpr ⟨hr1.1, Finset.not_disjoint_iff.mpr ⟨w, hw1, hwCov⟩⟩)
        · exact hr2.2 (Finset.mem_filter.mpr ⟨hr2.1, Finset.not_disjoint_iff.mpr ⟨w, hw2, hwCov⟩⟩)
      exact cfg.pure_edge_disjoint (Finset.mem_sdiff.mp hr1.1).1 (Finset.mem_sdiff.mp hr2.1).1
        (hFV _ (Finset.mem_sdiff.mp hr1.1).1).1 (hFV _ (Finset.mem_sdiff.mp hr2.1).1).1
        (hpure_V _ hr1.1) hdisjV
    · intro r hr; exact hpure_F r (Finset.mem_sdiff.mp (hJ_sub_cl hr)).1
    · intro r hr
      have hrP := (Finset.mem_sdiff.mp (hJ_sub_cl hr)).1
      exact ⟨Fof r, Vof r, (hFV r (Finset.mem_sdiff.mp hrP).1).1, subset_rfl, hpure_V r hrP⟩

/-- Step 3 quantitative bound on P_{Erem}(AllDirty) via the 5-event decomposition. -/
private lemma step3_allDirty_bound (hH3 : H3) {a b n m : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n) (hm_pos : 1 ≤ m)
    {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v} (hIso : GraphIso H1 H0) {P : TreePattern a n}
    {E_U : Finset (Sym2 (Fin n))} (hEU_in_U : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U)
    (cfg : WitnessCfg H1 H0 P E_U m)
    (k_sf t_sf t_bad : ℕ)
    (hk_ge : 2 * max H1.rooted.edgeCount H0.rooted.edgeCount + 2 ≤ k_sf)
    (ht_sf : t_sf = (2 * max H1.rooted.edgeCount H0.rooted.edgeCount) *
      (Nat.factorial (max H1.rooted.edgeCount H0.rooted.edgeCount) *
        (k_sf - 1) ^ (max H1.rooted.edgeCount H0.rooted.edgeCount) + 1))
    (ht_bad : t_bad = t_sf + k_sf * (2 * max H1.v H0.v * t_sf))
    (ht_le : t_bad ≤ m)
    (hp_half : (n : ℝ) ^ (-(a : ℝ) / (b : ℝ)) ≤ 1 / 2) :
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    let E0 := max H1.rooted.edgeCount H0.rooted.edgeCount
    let v_max := max H1.v H0.v
    let vP := Fintype.card (OmegaV H1 H0 P)
    let mu_pat : ℝ := ((P.forbH1.card + 2 * P.forbH0.card : ℕ) : ℝ)
    bernoulliProb cfg.Erem p (fun S' =>
      ∀ r ∈ cfg.Im, ¬(ForbH1At H1 H0 P (mkGraph (E_U ∪ (cfg.M ∪ S'))) (cfg.φ r) ∧
                      ForbH0At H1 H0 P (mkGraph (E_U ∪ (cfg.M ∪ S'))) (cfg.φ r))) ≤
    (E0 : ℝ) * (n : ℝ) ^ (2 * E0) *
      ((m : ℝ) * mu_pat * (2 * ((P.U.card + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ (k_sf - 2 * E0) +
    ((m : ℝ) * mu_pat * (2 * ((P.U.card + m * vP : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf +
    (n : ℝ) * ((m : ℝ) * mu_pat * (v_max : ℝ) / (n : ℝ)) ^ k_sf +
    ((m : ℝ) ^ 2 * mu_pat ^ 2 * (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf +
    (m : ℝ) ^ t_bad * (1 - Real.exp (-2 * mu_pat)) ^ (m - t_bad) := by
  classical
  intro p E0 v_max vP mu_pat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn
  have hmu0 : 0 ≤ mu_pat := Nat.cast_nonneg _
  have hr0 : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := Real.rpow_nonneg hn_pos.le _
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hv0 : 0 ≤ (v_max : ℝ) := Nat.cast_nonneg _
  have hErem_card_le : cfg.Erem.card ≤ n ^ 2 := by
    have hsub : cfg.Erem ⊆ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).image
        (fun q => s(q.1, q.2)) := fun ed _ => by
      induction ed using Sym2.ind with
      | _ u v => exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
    calc cfg.Erem.card
        ≤ (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).image (fun q => s(q.1, q.2))).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
      _ = n ^ 2 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, sq]
  -- Bound 1: BadCore
  have hb_core : bernoulliProb cfg.Erem p (cfg.BadCore k_sf) ≤
      (E0 : ℝ) * (n : ℝ) ^ (2 * E0) *
        ((m : ℝ) * mu_pat * (2 * ((P.U.card + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ (k_sf - 2 * E0) := by
    let Cores := (Finset.Icc 1 E0).biUnion fun j => cfg.Erem.powersetCard j
    have hCores_card : Cores.card ≤ E0 * (n ^ 2) ^ E0 := by
      calc Cores.card ≤ ∑ j ∈ Finset.Icc 1 E0, (cfg.Erem.powersetCard j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.Icc 1 E0, (n ^ 2) ^ E0 := Finset.sum_le_sum fun j hj => by
            have hj_le : j ≤ E0 := (Finset.mem_Icc.mp hj).2
            have hn2_pos : 0 < n ^ 2 := pow_pos (by omega) 2
            calc (cfg.Erem.powersetCard j).card ≤ cfg.Erem.card ^ j := card_powersetCard_le_pow _ _
              _ ≤ (n ^ 2) ^ j := Nat.pow_le_pow_left hErem_card_le j
              _ ≤ (n ^ 2) ^ E0 := Nat.pow_le_pow_right hn2_pos hj_le
        _ = (Finset.Icc 1 E0).card * (n ^ 2) ^ E0 := by rw [Finset.sum_const, smul_eq_mul]
        _ = E0 * (n ^ 2) ^ E0 := by rw [Nat.card_Icc]; simp
    have hB1_nn : 0 ≤ mu_pat * (2 * ((P.U.card + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) :=
      mul_nonneg (mul_nonneg hmu0 (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _)) hr0
    have hB1m_nn : 0 ≤ (m : ℝ) * mu_pat * (2 * ((P.U.card + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
      rw [show (m : ℝ) * mu_pat * (2 * ((P.U.card + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) =
        (m : ℝ) * (mu_pat * (2 * ((P.U.card + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) by ring]
      exact mul_nonneg hm0 hB1_nn
    have hper_C : ∀ C ∈ Cores,
        bernoulliProb cfg.Erem p (fun S' => C ⊆ S' ∧
          ∃ J ∈ cfg.Im.powersetCard (k_sf - 2 * E0),
            (∀ r ∈ J, ∀ ed ∈ C, ∀ w ∈ ed, w ∉ vertexBlock P.U (2 * m) r) ∧
            disjointOccFamily J (cfg.TaintAt (cfg.Vbase ∪ edgeVerts C) C) (S' \ C)) ≤
        ((m : ℝ) * mu_pat * (2 * ((P.U.card + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ (k_sf - 2 * E0) := by
      intro C hC
      rcases Finset.mem_biUnion.mp hC with ⟨j, hj, hCj⟩
      have hC_sub : C ⊆ cfg.Erem := (Finset.mem_powersetCard.mp hCj).1
      have hC_card_le : C.card ≤ E0 := (Finset.mem_powersetCard.mp hCj).2 ▸ (Finset.mem_Icc.mp hj).2
      let Vfix := cfg.Vbase ∪ edgeVerts C
      have hVfix_le : Vfix.card ≤ P.U.card + m * vP + 2 * E0 := by
        calc Vfix.card ≤ cfg.Vbase.card + (edgeVerts C).card := Finset.card_union_le _ _
          _ ≤ (P.U.card + m * vP) + 2 * C.card := Nat.add_le_add cfg.Vbase_card_le (card_edgeVerts_le C)
          _ ≤ P.U.card + m * vP + 2 * E0 := by omega
      have hcond := bernoulliProb_cond_subset cfg.Erem C hC_sub p (fun S' =>
        ∃ J ∈ cfg.Im.powersetCard (k_sf - 2 * E0),
          (∀ r ∈ J, ∀ ed ∈ C, ∀ w ∈ ed, w ∉ vertexBlock P.U (2 * m) r) ∧
          disjointOccFamily J (cfg.TaintAt Vfix C) (S' \ C))
      have hsimp_diff : bernoulliProb (cfg.Erem \ C) p (fun S'' =>
            ∃ J ∈ cfg.Im.powersetCard (k_sf - 2 * E0),
              (∀ r ∈ J, ∀ ed ∈ C, ∀ w ∈ ed, w ∉ vertexBlock P.U (2 * m) r) ∧
              disjointOccFamily J (cfg.TaintAt Vfix C) ((C ∪ S'') \ C)) =
          bernoulliProb (cfg.Erem \ C) p (fun S'' =>
            ∃ J ∈ cfg.Im.powersetCard (k_sf - 2 * E0),
              (∀ r ∈ J, ∀ ed ∈ C, ∀ w ∈ ed, w ∉ vertexBlock P.U (2 * m) r) ∧
              disjointOccFamily J (cfg.TaintAt Vfix C) S'') := by
        refine bernoulliProb_congr (cfg.Erem \ C) p fun S'' hS'' => ?_
        have hdisjCS : Disjoint C S'' := Disjoint.mono_right hS'' disjoint_sdiff_self_right
        have heq : (C ∪ S'') \ C = S'' := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn, fun h => ⟨Or.inr h, fun hc => Finset.disjoint_left.mp hdisjCS hc h⟩⟩
        rw [heq]
      have hper_J : ∀ J ∈ cfg.Im.powersetCard (k_sf - 2 * E0),
          bernoulliProb (cfg.Erem \ C) p (fun S'' =>
            (∀ r ∈ J, ∀ ed ∈ C, ∀ w ∈ ed, w ∉ vertexBlock P.U (2 * m) r) ∧
            disjointOccFamily J (cfg.TaintAt Vfix C) S'') ≤
          (mu_pat * (2 * ((P.U.card + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ (k_sf - 2 * E0) := by
        intro J hJ
        by_cases hall : ∀ r ∈ J, ∀ ed ∈ C, ∀ w ∈ ed, w ∉ vertexBlock P.U (2 * m) r
        · have hJsub : J ⊆ cfg.Im := (Finset.mem_powersetCard.mp hJ).1
          have hJcard : J.card = k_sf - 2 * E0 := (Finset.mem_powersetCard.mp hJ).2
          calc bernoulliProb (cfg.Erem \ C) p _
              ≤ bernoulliProb (cfg.Erem \ C) p (disjointOccFamily J (cfg.TaintAt Vfix C)) :=
                bernoulliProb_mono (cfg.Erem \ C) hp0 hp1 fun _ _ h => h.2
            _ ≤ ∏ r ∈ J, bernoulliProb (cfg.Erem \ C) p (cfg.TaintAt Vfix C r) :=
                bernoulliProb_bk_finset hH3 (cfg.Erem \ C) hp0 hp1 J _ fun r _ => cfg.taintAt_increasing Vfix C r
            _ ≤ ∏ _r ∈ J, (mu_pat * (2 * ((P.U.card + m * vP + 2 * E0 : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) :=
                Finset.prod_le_prod (fun r _ => bernoulliProb_nonneg _ hp0 hp1 _) fun r hr => by
                  have h1 := prob_taint_single_le ha hab hn hm_pos hIso hEU_in_U cfg Vfix Finset.subset_union_left C hC_sub
                    (fun ed hed w hwe => Finset.mem_union_right _ (mem_edgeVerts.mpr ⟨ed, hed, hwe⟩))
                    (hJsub hr) (hall r hr)
                  have hVfix_r : (Vfix.card : ℝ) ≤ ((P.U.card + m * vP + 2 * E0 : ℕ) : ℝ) := by exact_mod_cast hVfix_le
                  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
                      (mul_le_mul_of_nonneg_left hVfix_r (by norm_num)) _) hmu0) hr0)
            _ = _ := by rw [Finset.prod_const, hJcard]
        · have hzero : bernoulliProb (cfg.Erem \ C) p (fun S'' =>
              (∀ r ∈ J, ∀ ed ∈ C, ∀ w ∈ ed, w ∉ vertexBlock P.U (2 * m) r) ∧
              disjointOccFamily J (cfg.TaintAt Vfix C) S'') = 0 := by
            rw [bernoulliProb_congr (cfg.Erem \ C) p fun _ _ => ⟨fun h => hall h.1, False.elim⟩, bernoulliProb_false]
          rw [hzero]; exact pow_nonneg hB1_nn _
      have hpC_le1 : p ^ C.card ≤ 1 := pow_le_one₀ hp0 hp1
      calc bernoulliProb cfg.Erem p _
          = p ^ C.card * bernoulliProb (cfg.Erem \ C) p (fun S'' =>
              ∃ J ∈ cfg.Im.powersetCard (k_sf - 2 * E0),
                (∀ r ∈ J, ∀ ed ∈ C, ∀ w ∈ ed, w ∉ vertexBlock P.U (2 * m) r) ∧
                disjointOccFamily J (cfg.TaintAt Vfix C) S'') := by rw [hcond, hsimp_diff]
        _ ≤ 1 * bernoulliProb (cfg.Erem \ C) p _ :=
            mul_le_mul_of_nonneg_right hpC_le1 (bernoulliProb_nonneg _ hp0 hp1 _)
        _ = bernoulliProb (cfg.Erem \ C) p _ := one_mul _
        _ ≤ ∑ J ∈ cfg.Im.powersetCard (k_sf - 2 * E0), _ := bernoulliProb_exists_le (cfg.Erem \ C) hp0 hp1 _ _
        _ ≤ ∑ _J ∈ cfg.Im.powersetCard (k_sf - 2 * E0), _ := Finset.sum_le_sum hper_J
        _ = ((cfg.Im.powersetCard (k_sf - 2 * E0)).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m : ℝ) ^ (k_sf - 2 * E0)) * _ := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB1_nn _)
            have hc := card_powersetCard_le_pow cfg.Im (k_sf - 2 * E0)
            rw [cfg.hIm_card] at hc; exact_mod_cast hc
        _ = _ := by rw [← mul_pow]; congr 1; ring
    calc bernoulliProb cfg.Erem p (cfg.BadCore k_sf)
        ≤ bernoulliProb cfg.Erem p (fun S' => ∃ C ∈ Cores, C ⊆ S' ∧
            ∃ J ∈ cfg.Im.powersetCard (k_sf - 2 * E0),
              (∀ r ∈ J, ∀ ed ∈ C, ∀ w ∈ ed, w ∉ vertexBlock P.U (2 * m) r) ∧
              disjointOccFamily J (cfg.TaintAt (cfg.Vbase ∪ edgeVerts C) C) (S' \ C)) :=
          bernoulliProb_mono cfg.Erem hp0 hp1 fun S' _ ⟨C, hCsub, hC1, hCE0, hCS', J, hJsub, hJc, hJdisj, hJocc⟩ =>
            ⟨C, Finset.mem_biUnion.mpr ⟨C.card, Finset.mem_Icc.mpr ⟨hC1, hCE0⟩, Finset.mem_powersetCard.mpr ⟨hCsub, rfl⟩⟩,
             hCS', J, Finset.mem_powersetCard.mpr ⟨hJsub, hJc⟩, hJdisj, hJocc⟩
      _ ≤ ∑ C ∈ Cores, _ := bernoulliProb_exists_le cfg.Erem hp0 hp1 Cores _
      _ ≤ ∑ _C ∈ Cores, _ := Finset.sum_le_sum hper_C
      _ = (Cores.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((E0 : ℝ) * (n : ℝ) ^ (2 * E0)) * _ := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB1m_nn _)
          have h1 : ((E0 * (n ^ 2) ^ E0 : ℕ) : ℝ) = (E0 : ℝ) * (n : ℝ) ^ (2 * E0) := by
            push_cast; rw [← pow_mul]
          rw [← h1]; exact_mod_cast hCores_card
  -- Bound 2: BadTaintDisj
  have hb_taint : bernoulliProb cfg.Erem p (cfg.BadTaintDisj k_sf) ≤
      ((m : ℝ) * mu_pat * (2 * ((P.U.card + m * vP : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf := by
    have hB2_nn : 0 ≤ mu_pat * (2 * ((P.U.card + m * vP : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) :=
      mul_nonneg (mul_nonneg hmu0 (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _)) hr0
    have hper_J : ∀ J ∈ cfg.Im.powersetCard k_sf,
        bernoulliProb cfg.Erem p (disjointOccFamily J (cfg.TaintAt cfg.Vbase ∅)) ≤
          (mu_pat * (2 * ((P.U.card + m * vP : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf := by
      intro J hJ
      have hJsub := (Finset.mem_powersetCard.mp hJ).1
      have hJc := (Finset.mem_powersetCard.mp hJ).2
      calc bernoulliProb cfg.Erem p (disjointOccFamily J (cfg.TaintAt cfg.Vbase ∅))
          ≤ ∏ r ∈ J, bernoulliProb cfg.Erem p (cfg.TaintAt cfg.Vbase ∅ r) :=
            bernoulliProb_bk_finset hH3 cfg.Erem hp0 hp1 J _ fun r _ => cfg.taintAt_increasing cfg.Vbase ∅ r
        _ ≤ ∏ _r ∈ J, (mu_pat * (2 * ((P.U.card + m * vP : ℕ) : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) :=
            Finset.prod_le_prod (fun r _ => bernoulliProb_nonneg _ hp0 hp1 _) fun r hr => by
              have h1 := prob_taint_single_le ha hab hn hm_pos hIso hEU_in_U cfg cfg.Vbase subset_rfl ∅
                (Finset.empty_subset _) (by simp) (hJsub hr) (by simp)
              rw [Finset.sdiff_empty] at h1
              have hVb : (cfg.Vbase.card : ℝ) ≤ ((P.U.card + m * vP : ℕ) : ℝ) := by exact_mod_cast cfg.Vbase_card_le
              exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
                  (mul_le_mul_of_nonneg_left hVb (by norm_num)) _) hmu0) hr0)
        _ = _ := by rw [Finset.prod_const, hJc]
    calc bernoulliProb cfg.Erem p (cfg.BadTaintDisj k_sf)
        ≤ bernoulliProb cfg.Erem p (fun S' => ∃ J ∈ cfg.Im.powersetCard k_sf,
            disjointOccFamily J (cfg.TaintAt cfg.Vbase ∅) S') :=
          bernoulliProb_mono cfg.Erem hp0 hp1 fun S' _ ⟨J, hJsub, hJc, hocc⟩ =>
            ⟨J, Finset.mem_powersetCard.mpr ⟨hJsub, hJc⟩, hocc⟩
      _ ≤ ∑ J ∈ cfg.Im.powersetCard k_sf, _ := bernoulliProb_exists_le cfg.Erem hp0 hp1 _ _
      _ ≤ ∑ _J ∈ cfg.Im.powersetCard k_sf, _ := Finset.sum_le_sum hper_J
      _ = ((cfg.Im.powersetCard k_sf).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) ^ k_sf) * _ := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB2_nn _)
          have hc := card_powersetCard_le_pow cfg.Im k_sf; rw [cfg.hIm_card] at hc; exact_mod_cast hc
      _ = _ := by rw [← mul_pow]; congr 1; ring
  -- Bound 3: BadMultDisj
  have hb_mult : bernoulliProb cfg.Erem p (cfg.BadMultDisj k_sf) ≤
      (n : ℝ) * ((m : ℝ) * mu_pat * (v_max : ℝ) / (n : ℝ)) ^ k_sf := by
    have hB3_nn : 0 ≤ mu_pat * (v_max : ℝ) / (n : ℝ) := div_nonneg (mul_nonneg hmu0 hv0) hn_pos.le
    have hB3m_nn : 0 ≤ (m : ℝ) * mu_pat * (v_max : ℝ) / (n : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg hm0 hmu0) hv0) hn_pos.le
    have hper_z : ∀ z ∈ cfg.Vrem,
        bernoulliProb cfg.Erem p (fun S' => ∃ J ∈ cfg.Im.powersetCard k_sf,
          disjointOccFamily J (cfg.PureHit z) S') ≤
        ((m : ℝ) * mu_pat * (v_max : ℝ) / (n : ℝ)) ^ k_sf := by
      intro z _
      calc bernoulliProb cfg.Erem p _
          ≤ ∑ J ∈ cfg.Im.powersetCard k_sf, bernoulliProb cfg.Erem p (disjointOccFamily J (cfg.PureHit z)) :=
            bernoulliProb_exists_le cfg.Erem hp0 hp1 _ _
        _ ≤ ∑ _J ∈ cfg.Im.powersetCard k_sf, (mu_pat * (v_max : ℝ) / (n : ℝ)) ^ k_sf :=
            Finset.sum_le_sum fun J hJ => by
              calc bernoulliProb cfg.Erem p (disjointOccFamily J (cfg.PureHit z))
                  ≤ ∏ r ∈ J, bernoulliProb cfg.Erem p (cfg.PureHit z r) :=
                    bernoulliProb_bk_finset hH3 cfg.Erem hp0 hp1 J _ fun r _ => cfg.pureHit_increasing z r
                _ ≤ ∏ _r ∈ J, (mu_pat * (v_max : ℝ) / (n : ℝ)) :=
                    Finset.prod_le_prod (fun r _ => bernoulliProb_nonneg _ hp0 hp1 _) fun r _ =>
                      prob_pure_hitting_z_le ha hab hn cfg z r
                _ = (mu_pat * (v_max : ℝ) / (n : ℝ)) ^ k_sf := by
                    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
        _ = ((cfg.Im.powersetCard k_sf).card : ℝ) * (mu_pat * (v_max : ℝ) / (n : ℝ)) ^ k_sf := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) ^ k_sf * (mu_pat * (v_max : ℝ) / (n : ℝ)) ^ k_sf := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB3_nn _)
            have hc := card_powersetCard_le_pow cfg.Im k_sf; rw [cfg.hIm_card] at hc; exact_mod_cast hc
        _ = ((m : ℝ) * mu_pat * (v_max : ℝ) / (n : ℝ)) ^ k_sf := by rw [← mul_pow]; congr 1; ring
    have hVrem_le : cfg.Vrem.card ≤ n := by
      calc cfg.Vrem.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card Finset.sdiff_subset
        _ = n := Fintype.card_fin n
    calc bernoulliProb cfg.Erem p (cfg.BadMultDisj k_sf)
        ≤ bernoulliProb cfg.Erem p (fun S' => ∃ z ∈ cfg.Vrem, ∃ J ∈ cfg.Im.powersetCard k_sf,
            disjointOccFamily J (cfg.PureHit z) S') :=
          bernoulliProb_mono cfg.Erem hp0 hp1 fun S' _ ⟨z, hz, J, hJs, hJc, hocc⟩ =>
            ⟨z, hz, J, Finset.mem_powersetCard.mpr ⟨hJs, hJc⟩, hocc⟩
      _ ≤ ∑ z ∈ cfg.Vrem, _ := bernoulliProb_exists_le cfg.Erem hp0 hp1 cfg.Vrem _
      _ ≤ ∑ _z ∈ cfg.Vrem, _ := Finset.sum_le_sum hper_z
      _ = (cfg.Vrem.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hVrem_le) (pow_nonneg hB3m_nn _)
  -- Bound 4: BadOvPairs
  have hb_ov : bernoulliProb cfg.Erem p (cfg.BadOvPairs k_sf) ≤
      ((m : ℝ) ^ 2 * mu_pat ^ 2 * (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf := by
    have hB4_nn : 0 ≤ mu_pat ^ 2 * (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (mul_nonneg (by norm_num) hv0) _)) hr0
    let Qset := (cfg.Im ×ˢ cfg.Im).powersetCard k_sf
    have hQset_card : Qset.card ≤ (m ^ 2) ^ k_sf := by
      have hc := card_powersetCard_le_pow (cfg.Im ×ˢ cfg.Im) k_sf
      rwa [Finset.card_product, cfg.hIm_card, ← sq] at hc
    have hper_Q : ∀ Q ∈ Qset,
        bernoulliProb cfg.Erem p (fun S' => (∀ q ∈ Q, q.1 ≠ q.2) ∧
          disjointOccFamily Q (fun q => cfg.PureOvPair q.1 q.2) S') ≤
        (mu_pat ^ 2 * (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ k_sf := by
      intro Q hQ
      by_cases hne_all : ∀ q ∈ Q, q.1 ≠ q.2
      · have hQsub := (Finset.mem_powersetCard.mp hQ).1
        have hQc := (Finset.mem_powersetCard.mp hQ).2
        calc bernoulliProb cfg.Erem p _
            ≤ bernoulliProb cfg.Erem p (disjointOccFamily Q (fun q => cfg.PureOvPair q.1 q.2)) :=
              bernoulliProb_mono cfg.Erem hp0 hp1 fun _ _ h => h.2
          _ ≤ ∏ q ∈ Q, bernoulliProb cfg.Erem p (cfg.PureOvPair q.1 q.2) :=
              bernoulliProb_bk_finset hH3 cfg.Erem hp0 hp1 Q _ fun q _ => cfg.pureOvPair_increasing q.1 q.2
          _ ≤ ∏ _q ∈ Q, (mu_pat ^ 2 * (2 * (v_max : ℝ)) ^ v_max * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) :=
              Finset.prod_le_prod (fun q _ => bernoulliProb_nonneg _ hp0 hp1 _) fun q hq => by
                have hqp := Finset.mem_product.mp (hQsub hq)
                exact prob_pure_overlap_pair_le ha hab hn cfg hqp.1 hqp.2 (hne_all q hq)
          _ = _ := by rw [Finset.prod_const, hQc]
      · have hzero : bernoulliProb cfg.Erem p (fun S' => (∀ q ∈ Q, q.1 ≠ q.2) ∧
            disjointOccFamily Q (fun q => cfg.PureOvPair q.1 q.2) S') = 0 := by
          rw [bernoulliProb_congr cfg.Erem p fun _ _ => ⟨fun h => hne_all h.1, False.elim⟩, bernoulliProb_false]
        rw [hzero]; exact pow_nonneg hB4_nn _
    calc bernoulliProb cfg.Erem p (cfg.BadOvPairs k_sf)
        ≤ bernoulliProb cfg.Erem p (fun S' => ∃ Q ∈ Qset, (∀ q ∈ Q, q.1 ≠ q.2) ∧
            disjointOccFamily Q (fun q => cfg.PureOvPair q.1 q.2) S') :=
          bernoulliProb_mono cfg.Erem hp0 hp1 fun S' _ ⟨Q, hQs, hQc, hne, hocc⟩ =>
            ⟨Q, Finset.mem_powersetCard.mpr ⟨hQs, hQc⟩, hne, hocc⟩
      _ ≤ ∑ Q ∈ Qset, _ := bernoulliProb_exists_le cfg.Erem hp0 hp1 Qset _
      _ ≤ ∑ _Q ∈ Qset, _ := Finset.sum_le_sum hper_Q
      _ = (Qset.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) ^ 2) ^ k_sf * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hQset_card) (pow_nonneg hB4_nn _)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  -- Bound 5: LargePureDisj
  have hb_pure : bernoulliProb cfg.Erem p (cfg.LargePureDisj t_bad) ≤
      (m : ℝ) ^ t_bad * (1 - Real.exp (-2 * mu_pat)) ^ (m - t_bad) := by
    have hpow_card : (cfg.Im.powersetCard (m - t_bad)).card ≤ m ^ t_bad := by
      rw [Finset.card_powersetCard, cfg.hIm_card, Nat.choose_symm ht_le,
          ← cfg.hIm_card, ← Finset.card_powersetCard]
      exact card_powersetCard_le_pow cfg.Im t_bad
    have h1_nonneg : 0 ≤ 1 - Real.exp (-2 * mu_pat) := by
      have : Real.exp (-2 * mu_pat) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    calc bernoulliProb cfg.Erem p (cfg.LargePureDisj t_bad)
        ≤ bernoulliProb cfg.Erem p (fun S' => ∃ J ∈ cfg.Im.powersetCard (m - t_bad),
            disjointOccFamily J cfg.PureAt S') :=
          bernoulliProb_mono cfg.Erem hp0 hp1 fun S' _ ⟨J, hJs, hJc, hocc⟩ =>
            ⟨J, Finset.mem_powersetCard.mpr ⟨hJs, hJc⟩, hocc⟩
      _ ≤ ∑ J ∈ cfg.Im.powersetCard (m - t_bad), bernoulliProb cfg.Erem p (disjointOccFamily J cfg.PureAt) :=
          bernoulliProb_exists_le cfg.Erem hp0 hp1 _ _
      _ ≤ ∑ _J ∈ cfg.Im.powersetCard (m - t_bad), (1 - Real.exp (-2 * mu_pat)) ^ (m - t_bad) :=
          Finset.sum_le_sum fun J hJ => by
            calc bernoulliProb cfg.Erem p (disjointOccFamily J cfg.PureAt)
                ≤ ∏ r ∈ J, bernoulliProb cfg.Erem p (cfg.PureAt r) :=
                  bernoulliProb_bk_finset hH3 cfg.Erem hp0 hp1 J _ fun r _ => cfg.pureAt_increasing r
              _ ≤ ∏ _r ∈ J, (1 - Real.exp (-2 * mu_pat)) :=
                  Finset.prod_le_prod (fun r _ => bernoulliProb_nonneg _ hp0 hp1 _) fun r _ =>
                    prob_pure_single_le hH3 ha hab hn cfg r hp_half
              _ = (1 - Real.exp (-2 * mu_pat)) ^ (m - t_bad) := by
                  rw [Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
      _ = ((cfg.Im.powersetCard (m - t_bad)).card : ℝ) * (1 - Real.exp (-2 * mu_pat)) ^ (m - t_bad) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ t_bad * (1 - Real.exp (-2 * mu_pat)) ^ (m - t_bad) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hpow_card) (pow_nonneg h1_nonneg _)
  -- Combine all 5 bounds via allDirty_decomp
  have h5 : bernoulliProb cfg.Erem p (fun S' =>
        ∀ r ∈ cfg.Im, ¬(ForbH1At H1 H0 P (mkGraph (E_U ∪ (cfg.M ∪ S'))) (cfg.φ r) ∧
                        ForbH0At H1 H0 P (mkGraph (E_U ∪ (cfg.M ∪ S'))) (cfg.φ r))) ≤
      bernoulliProb cfg.Erem p (cfg.BadCore k_sf) +
      bernoulliProb cfg.Erem p (cfg.BadTaintDisj k_sf) +
      bernoulliProb cfg.Erem p (cfg.BadMultDisj k_sf) +
      bernoulliProb cfg.Erem p (cfg.BadOvPairs k_sf) +
      bernoulliProb cfg.Erem p (cfg.LargePureDisj t_bad) := by
    have h0 := bernoulliProb_mono cfg.Erem hp0 hp1 (fun S' hS' hD =>
      allDirty_decomp hH3 hIso cfg hEU_in_U k_sf hk_ge t_sf t_bad ht_sf ht_bad ht_le hS' hD)
    have h1 := bernoulliProb_or_le cfg.Erem hp0 hp1 (cfg.BadCore k_sf)
      (fun S' => cfg.BadTaintDisj k_sf S' ∨ cfg.BadMultDisj k_sf S' ∨ cfg.BadOvPairs k_sf S' ∨ cfg.LargePureDisj t_bad S')
    have h2 := bernoulliProb_or_le cfg.Erem hp0 hp1 (cfg.BadTaintDisj k_sf)
      (fun S' => cfg.BadMultDisj k_sf S' ∨ cfg.BadOvPairs k_sf S' ∨ cfg.LargePureDisj t_bad S')
    have h3 := bernoulliProb_or_le cfg.Erem hp0 hp1 (cfg.BadMultDisj k_sf)
      (fun S' => cfg.BadOvPairs k_sf S' ∨ cfg.LargePureDisj t_bad S')
    have h4 := bernoulliProb_or_le cfg.Erem hp0 hp1 (cfg.BadOvPairs k_sf) (cfg.LargePureDisj t_bad)
    linarith
  linarith

/-- Auxiliary numeric parameters for `prob_realizePattern_fail_le`. -/

private lemma prob_realizePattern_fail_le (hH3 : H3) (hH4 : H4) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (hIso : GraphIso H1 H0) :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ (P : TreePattern a n) (E_U : Finset (Sym2 (Fin n))),
      (∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U) →
      ((Fintype.card (OmegaV H1 H0 P) : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)) →
      ((P.U.card : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)) →
      (((P.forbH1.card + 2 * P.forbH0.card : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)) →
      let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
      bernoulliProb (freeEdges n P.U) p (fun S => ¬RealizePattern H1 H0 P E_U S) ≤
        Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) := by
  let E0 := max H1.rooted.edgeCount H0.rooted.edgeCount
  let v_max := max H1.v H0.v
  have hE0_pos : 1 ≤ E0 := by
    have hmem : s(Sum.inl (0 : Fin 1), Sum.inr H1.special) ∈ H1.rooted.graph.edgeFinset :=
      H1.rooted.graph.mem_edgeFinset.mpr H1.root_adj_special
    exact le_trans (Finset.card_pos.mpr ⟨_, hmem⟩) (le_max_left _ _)
  have hvmax_pos : 1 ≤ v_max := le_trans H1.hv_pos (le_max_left _ _)
  obtain ⟨N0, hN0_num⟩ := hH4 a b E0 v_max ha hab hE0_pos hvmax_pos
  refine ⟨max N0 2, fun n hn P E_U hEU_in_U hvP_le hU_le hmu_le => ?_⟩
  intro p
  have hn_one : 1 ≤ n := by omega
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn_one
  obtain ⟨m, k_sf, hm_pos, hk_ge, h2tbad_le_m, hp_half, hs1_bound, hpar⟩ := hN0_num n (by omega)
  let t_sf := 2 * E0 * (Nat.factorial E0 * (k_sf - 1) ^ E0 + 1)
  let t_bad := t_sf + k_sf * (2 * v_max * t_sf)
  obtain ⟨hU_half, hnat_block, hsmall_s1, hterm1, hterm2, hterm3, hterm4, hterm5⟩ :=
    hpar (Fintype.card (OmegaV H1 H0 P)) P.U.card (P.forbH1.card + 2 * P.forbH0.card) hvP_le hU_le hmu_le
  have hsB_ge : 2 * Fintype.card (OmegaV H1 H0 P) ≤ (Finset.univ \ P.U).card / (2 * m) := by
    have hVfree : (Finset.univ \ P.U).card = n - P.U.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hVfree, Nat.le_div_iff_mul_le (by omega : 0 < 2 * m)]
    exact Nat.le_sub_of_add_le hnat_block
  change 2 * t_bad ≤ m at h2tbad_le_m
  have ht_le : t_bad ≤ m := by omega
  have hstep1 := step1_multi_block H1 H0 ha hab P m hm_pos hU_half hsB_ge hsmall_s1
  have hstep2 : bernoulliProb (freeEdges n P.U) p
      (fun S => m ≤ (posBlocks H1 H0 P (2 * m) S).card ∧ ¬RealizePattern H1 H0 P E_U S) ≤
      (5 / 8 : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) := by
    refine step2_minimal_witness_harris hH3 H1 H0 P E_U m hm_pos p
      ((5 / 8 : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4))) hp0 hp1
      (mul_nonneg (by norm_num) (Real.exp_pos _).le) fun Im hIm φ hφB => ?_
    let cfg : WitnessCfg H1 H0 P E_U m := ⟨Im, hIm, φ, hφB⟩
    have h3 := step3_allDirty_bound hH3 ha hab hn_one hm_pos hIso hEU_in_U cfg k_sf t_sf t_bad hk_ge rfl rfl ht_le hp_half
    exact h3.trans ((add_le_add (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4) hterm5).trans_eq (by ring))
  have hsplit : bernoulliProb (freeEdges n P.U) p (fun S => ¬RealizePattern H1 H0 P E_U S) ≤
      bernoulliProb (freeEdges n P.U) p (fun S => (posBlocks H1 H0 P (2 * m) S).card < m) +
      bernoulliProb (freeEdges n P.U) p (fun S => m ≤ (posBlocks H1 H0 P (2 * m) S).card ∧ ¬RealizePattern H1 H0 P E_U S) := by
    refine le_trans (bernoulliProb_mono (freeEdges n P.U) hp0 hp1 fun S _ hno => ?_)
      (bernoulliProb_or_le (freeEdges n P.U) hp0 hp1 _ _)
    by_cases hlt : (posBlocks H1 H0 P (2 * m) S).card < m
    · exact Or.inl hlt
    · exact Or.inr ⟨Nat.le_of_not_lt hlt, hno⟩
  linarith only [hsplit, hstep1, hs1_bound, hstep2, Real.exp_pos (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4))]

/-- Law of total probability upper bound on a disjoint union E1 ∪ E2. -/
private lemma bernoulliProb_partition_le {α : Type*} [DecidableEq α]
    (E1 E2 : Finset α) (hdisj : Disjoint E1 E2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset α → Prop) (B : ℝ)
    (hB : ∀ S1 ⊆ E1, bernoulliProb E2 p (fun S2 => A (S1 ∪ S2)) ≤ B) :
    bernoulliProb (E1 ∪ E2) p A ≤ B := by
  induction E1 using Finset.induction_on generalizing A with
  | empty =>
    simpa only [Finset.empty_union] using hB ∅ (Finset.empty_subset _)
  | @insert e E1 he ih =>
    have he_not : e ∉ E1 ∪ E2 := by
      rw [Finset.mem_union]; push Not
      exact ⟨he, Finset.disjoint_left.mp hdisj (Finset.mem_insert_self e E1)⟩
    have hdisj' : Disjoint E1 E2 := Finset.disjoint_of_subset_left (Finset.subset_insert e E1) hdisj
    rw [Finset.insert_union, bernoulliProb_insert he_not]
    have h1 : bernoulliProb (E1 ∪ E2) p A ≤ B :=
      ih hdisj' A (fun S1 hS1 => hB S1 (hS1.trans (Finset.subset_insert e E1)))
    have h2 : bernoulliProb (E1 ∪ E2) p (fun S => A (insert e S)) ≤ B :=
      ih hdisj' (fun S => A (insert e S)) (fun S1 hS1 => by
        have hsub : insert e S1 ⊆ insert e E1 := Finset.insert_subset_insert e hS1
        have hcongr : bernoulliProb E2 p (fun S2 => A (insert e (S1 ∪ S2))) =
            bernoulliProb E2 p (fun S2 => A (insert e S1 ∪ S2)) :=
          bernoulliProb_congr E2 p fun S2 _ => by rw [Finset.insert_union]
        rw [hcongr]; exact hB (insert e S1) hsub)
    nlinarith only [hp0, hp1, h1, h2]

/-- Base-2 tower function: tower 0 = 1, tower (k + 1) = 2 ^ (tower k). -/
private def tower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tower k

private def towerPrefix : ℕ → ℕ
  | 0 => 0
  | k + 1 => towerPrefix k + tower k

/-- Vertex-count sequence n_h = 2 ^ ((tower h) ^ 12). -/
private def nSeq (h : ℕ) : ℕ := 2 ^ ((tower h) ^ 12)

private lemma tower_pos (k : ℕ) : 1 ≤ tower k := by
  cases k with
  | zero => simp [tower]
  | succ k => exact Nat.one_le_two_pow

private lemma tower_lt_succ (k : ℕ) : tower k < tower (k + 1) := by
  simpa only [tower] using Nat.lt_two_pow_self (n := tower k)

private lemma tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ tower_lt_succ

private lemma tower_ge_succ (k : ℕ) : k + 1 ≤ tower k := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    have hlt := tower_lt_succ k
    omega

private lemma towerPrefix_mono {a b : ℕ} (h : a ≤ b) : towerPrefix a ≤ towerPrefix b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma towerPrefix_le (h : ℕ) : towerPrefix (h + 1) ≤ (h + 1) * tower h := by
  induction h with
  | zero => simp [towerPrefix, tower]
  | succ h ih =>
    have h1 : towerPrefix (h + 1) ≤ (h + 1) * tower (h + 1) :=
      ih.trans (Nat.mul_le_mul_left (h + 1) (tower_strictMono.monotone (Nat.le_succ h)))
    calc towerPrefix (h + 2) = towerPrefix (h + 1) + tower (h + 1) := rfl
      _ ≤ (h + 1) * tower (h + 1) + tower (h + 1) := Nat.add_le_add_right h1 _
      _ = (h + 2) * tower (h + 1) := by ring

private lemma sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith only [hk]
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma pow_thirteen_le_two_pow {m : ℕ} (hm : 100 ≤ m) : m ^ 13 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 13 ≤ 2 * k ^ 13 := by
      have h100 : (k + 1) * 100 ≤ 101 * k := by omega
      have hpow : ((k + 1) * 100) ^ 13 ≤ (101 * k) ^ 13 := Nat.pow_le_pow_left h100 13
      have h101 : 101 ^ 13 ≤ 2 * 100 ^ 13 := by norm_num
      have h2 : (k + 1) ^ 13 * 100 ^ 13 ≤ (2 * k ^ 13) * 100 ^ 13 := by
        calc (k + 1) ^ 13 * 100 ^ 13 = ((k + 1) * 100) ^ 13 := (mul_pow _ _ _).symm
          _ ≤ (101 * k) ^ 13 := hpow
          _ = 101 ^ 13 * k ^ 13 := mul_pow _ _ _
          _ ≤ (2 * 100 ^ 13) * k ^ 13 := Nat.mul_le_mul_right _ h101
          _ = (2 * k ^ 13) * 100 ^ 13 := by ring
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    calc (k + 1) ^ 13 ≤ 2 * k ^ 13 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma tower_gt_poly (C : ℕ) :
    ∃ H0 : ℕ, ∀ h : ℕ, H0 ≤ h → C * ((tower h) ^ 12 + 10) < tower (h + 1) := by
  refine ⟨2 * C + 100, fun h hh => ?_⟩
  set m := tower h
  have hm_ge : 2 * C + 101 ≤ m := le_trans (by omega) (tower_ge_succ h)
  have hm12 : 10 ≤ m ^ 12 := by
    have h1 : 10 ≤ m := by omega
    calc 10 ≤ m := h1
      _ = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : C * (m ^ 12 + 10) ≤ (2 * C) * m ^ 12 := by
    calc C * (m ^ 12 + 10) ≤ C * (m ^ 12 + m ^ 12) := Nat.mul_le_mul_left C (Nat.add_le_add_left hm12 _)
      _ = (2 * C) * m ^ 12 := by ring
  have h2 : (2 * C) * m ^ 12 < m * m ^ 12 :=
    Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) 12)
  have h3 : m * m ^ 12 = m ^ 13 := by ring
  have h4 : m ^ 13 ≤ tower (h + 1) := pow_thirteen_le_two_pow (by omega)
  omega

private lemma h_mul_tower_prev_le {h : ℕ} (hh : 3 ≤ h) : h * tower (h - 1) ≤ tower h := by
  have hm_ge4 : 4 ≤ tower (h - 1) := by
    have : tower 2 ≤ tower (h - 1) := tower_strictMono.monotone (by omega)
    simpa [tower] using this
  have hh_le : h ≤ tower (h - 1) := by
    have h1 := tower_ge_succ (h - 1)
    omega
  have heq : tower h = 2 ^ tower (h - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rfl
  rw [heq]
  calc h * tower (h - 1) ≤ tower (h - 1) * tower (h - 1) := Nat.mul_le_mul_right _ hh_le
    _ = (tower (h - 1)) ^ 2 := (sq _).symm
    _ ≤ 2 ^ tower (h - 1) := sq_le_two_pow hm_ge4

private lemma natLog2_nSeq (h : ℕ) : Nat.log 2 (nSeq h) = (tower h) ^ 12 := by
  unfold nSeq
  exact Nat.log_pow (by norm_num : 1 < 2) _

private lemma nSeq_ge_tower (h : ℕ) : tower h ≤ nSeq h := by
  unfold nSeq
  have h1 : tower h ≤ (tower h) ^ 12 := by
    calc tower h = (tower h) ^ 1 := (pow_one _).symm
      _ ≤ (tower h) ^ 12 := Nat.pow_le_pow_right (tower_pos h) (by omega)
  exact h1.trans (Nat.lt_two_pow_self.le)

private lemma nSeq_strictMono : StrictMono nSeq := by
  intro a b hab
  unfold nSeq
  exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_left (tower_strictMono hab) (by norm_num))

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith only [Real.exp_one_lt_d9]
    nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
  have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hexp
  rwa [Real.log_exp] at hlog

private lemma log_nSeq_ge (h : ℕ) : (1 / 2 : ℝ) * (tower h : ℝ) ^ 12 ≤ Real.log (nSeq h : ℝ) := by
  have heq : (nSeq h : ℝ) = (2 : ℝ) ^ ((tower h) ^ 12) := by
    unfold nSeq; push_cast; rfl
  rw [heq, Real.log_pow]
  have h1 : ((tower h ^ 12 : ℕ) : ℝ) = (tower h : ℝ) ^ 12 := by push_cast; rfl
  rw [h1]
  have hnn : (0 : ℝ) ≤ (tower h : ℝ) ^ 12 := pow_nonneg (Nat.cast_nonneg _) 12
  have hmul := mul_le_mul_of_nonneg_left half_le_log_two hnn
  linarith only [hmul]

private lemma q_nSeq_ge (h : ℕ) : (1 / 2 : ℝ) * (tower h : ℝ) ^ 3 ≤ (Real.log (nSeq h : ℝ)) ^ ((1 : ℝ) / 4) := by
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (tower h : ℝ) ^ 3 :=
    mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 3)
  have hpow4 : ((1 / 2 : ℝ) * (tower h : ℝ) ^ 3) ^ 4 ≤ Real.log (nSeq h : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * (tower h : ℝ) ^ 3) ^ 4 = (1 / 16 : ℝ) * (tower h : ℝ) ^ 12 := by ring
    rw [h1]
    have h12_nn : (0 : ℝ) ≤ (tower h : ℝ) ^ 12 := pow_nonneg (Nat.cast_nonneg _) 12
    linarith only [log_nSeq_ge h, h12_nn]
  have hr := Real.rpow_le_rpow (pow_nonneg hnn 4) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hsimp : (((1 / 2 : ℝ) * (tower h : ℝ) ^ 3) ^ 4) ^ ((1 : ℝ) / 4) = (1 / 2 : ℝ) * (tower h : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
  rwa [hsimp] at hr

/-- Exact cardinality of B1(y') under IsPowerStepOn S y': |B1(y')| = 2^|S|. -/
private lemma card_B1_of_isPowerStepOn {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (y' : Fin n)
    (hstep : IsPowerStepOn H1 H0 G S y') :
    (B1 H1 G y').card = 2 ^ S.card := by
  classical
  rcases hstep with ⟨hext, hempty, hadd⟩
  let Φ : Fin n → Finset (Fin n) := fun z => S.filter (fun u => EStar H0 G z u)
  rw [← Finset.card_powerset]
  refine Finset.card_bij (fun z _ => Φ z) ?_ ?_ ?_
  · intro z _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ S)
  · intro z1 hz1 z2 hz2 hΦ
    by_contra hne
    rcases hext z1 z2 ((mem_B1 H1 G y' z1).mp hz1) ((mem_B1 H1 G y' z2).mp hz2) hne with ⟨u, huS, hdiff⟩
    have hmem : u ∈ Φ z1 ↔ u ∈ Φ z2 := by rw [hΦ]
    simp only [Φ, Finset.mem_filter, huS, true_and] at hmem
    exact hdiff hmem
  · intro T hT
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    induction T using Finset.induction_on with
    | empty =>
      rcases hempty with ⟨z, hzR, hz_no⟩
      refine ⟨z, (mem_B1 H1 G y' z).mpr hzR, ?_⟩
      ext u; simp only [Φ, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hu => hz_no u hu
    | @insert u0 T' hu0 ih =>
      have hu0S : u0 ∈ S := hTsub (Finset.mem_insert_self u0 T')
      have hT'sub : T' ⊆ S := (Finset.subset_insert u0 T').trans hTsub
      rcases ih (Finset.mem_powerset.mpr hT'sub) hT'sub with ⟨z, hzB, hzΦ⟩
      rcases hadd z u0 ((mem_B1 H1 G y' z).mp hzB) hu0S with ⟨z', hz'R, hz'u0, hz'rest⟩
      refine ⟨z', (mem_B1 H1 G y' z').mpr hz'R, ?_⟩
      ext u
      simp only [Φ, Finset.mem_filter, Finset.mem_insert]
      by_cases hu : u = u0
      · subst hu; simp [hu0S, hz'u0]
      · constructor
        · rintro ⟨huS, hE⟩
          right
          have hEz : EStar H0 G z u := (hz'rest u huS hu).mp hE
          have : u ∈ Φ z := Finset.mem_filter.mpr ⟨huS, hEz⟩
          rwa [hzΦ] at this
        · rintro (rfl | huT')
          · exact (hu rfl).elim
          · have huS : u ∈ S := hT'sub huT'
            have hEz : EStar H0 G z u := by
              have : u ∈ Φ z := hzΦ.symm ▸ huT'
              exact (Finset.mem_filter.mp this).2
            exact ⟨huS, (hz'rest u huS hu).mpr hEz⟩

private lemma card_B1_of_isPowerStep {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (G : SimpleGraph (Fin n)) (y y' : Fin n) (hstep : IsPowerStep H1 H0 G y y') :
    (B1 H1 G y').card = 2 ^ (B1 H1 G y).card :=
  card_B1_of_isPowerStepOn H1 H0 G (B1 H1 G y) y' ((isPowerStep_iff_on H1 H0 G y y').mp hstep)

/-- Extraction helpers from a realized TreePattern. -/
private lemma realize_R1_child {a b n : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U S : Finset (Sym2 (Fin n))}
    {φ : OmegaV H1 H0 P ↪ Fin n} {hdisj : ∀ z, φ z ∉ P.U}
    (hsub : omegaEdges H1 H0 P φ hdisj ⊆ S) (c : Fin P.numChild) :
    R1 H1 (mkGraph (E_U ∪ S)) (φ (.inl (P.parent c))) (φ (.inl (P.childIdx c))) := by
  refine ⟨h1MapOf H1 H0 P φ c, ?_, h1MapOf_inl H1 H0 P φ c 0, h1MapOf_inr_spec H1 H0 P φ c⟩
  rw [IsCopyH1, isRootedCopy_mkGraph_iff]
  intro e he
  exact Finset.mem_union_right E_U (hsub (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, he⟩)))

private lemma realize_EStar_posH0 {a b n : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U S : Finset (Sym2 (Fin n))}
    {φ : OmegaV H1 H0 P ↪ Fin n} {hdisj : ∀ z, φ z ∉ P.U}
    (hsub : omegaEdges H1 H0 P φ hdisj ⊆ S)
    {e0 : Fin (P.numRoot + P.numChild) × (Fin (P.numRoot + P.numChild) ⊕ Fin n)}
    (he0 : e0 ∈ P.posH0) :
    EStar H0 (mkGraph (E_U ∪ S)) (φ (.inl e0.1))
      (match e0.2 with | .inl q => φ (.inl q) | .inr u => u) := by
  left
  refine ⟨h0MapOf H1 H0 P φ hdisj ⟨e0, he0⟩, ?_,
    h0MapOf_inl0 H1 H0 P φ hdisj ⟨e0, he0⟩, h0MapOf_inl1 H1 H0 P φ hdisj ⟨e0, he0⟩⟩
  rw [IsCopyH0, isRootedCopy_mkGraph_iff]
  intro e he
  exact Finset.mem_union_right E_U (hsub (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨⟨e0, he0⟩, Finset.mem_univ _, he⟩)))

private lemma realize_R1_forbH1_iff {a b n : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U S : Finset (Sym2 (Fin n))}
    {φ : OmegaV H1 H0 P ↪ Fin n} {hdisj : ∀ z, φ z ∉ P.U}
    (hsub : omegaEdges H1 H0 P φ hdisj ⊆ S)
    (hforb1 : ForbH1At H1 H0 P (mkGraph (E_U ∪ S)) φ)
    {x : Fin (P.numRoot + P.numChild)} (hx : x ∈ P.forbH1) (v : Fin n) :
    R1 H1 (mkGraph (E_U ∪ S)) (φ (.inl x)) v ↔
      ∃ c : Fin P.numChild, P.parent c = x ∧ v = φ (.inl (P.childIdx c)) := by
  constructor
  · rintro ⟨f, hfc, hf0, hfs⟩
    rcases hforb1 x hx f hfc hf0 with ⟨c, hpc, hfv⟩
    exact ⟨c, hpc, hfs.symm.trans hfv⟩
  · rintro ⟨c, rfl, rfl⟩
    exact realize_R1_child hsub c

private lemma realize_not_EStar_forbH0 {a b n : ℕ} {H1 : GraphH1 a b} {H0 : GraphH0 a b H1.v}
    {P : TreePattern a n} {E_U S : Finset (Sym2 (Fin n))}
    {φ : OmegaV H1 H0 P ↪ Fin n}
    (hforb0 : ForbH0At H1 H0 P (mkGraph (E_U ∪ S)) φ)
    {e0 : Fin (P.numRoot + P.numChild) × (Fin (P.numRoot + P.numChild) ⊕ Fin n)}
    (he0 : e0 ∈ P.forbH0) :
    ¬EStar H0 (mkGraph (E_U ∪ S)) (φ (.inl e0.1))
      (match e0.2 with | .inl q => φ (.inl q) | .inr u => u) := by
  rintro (⟨f, hfc, hf0, hf1⟩ | ⟨f, hfc, hf0, hf1⟩)
  · exact hforb0 e0 he0 f hfc (Or.inl ⟨hf0, hf1⟩)
  · exact hforb0 e0 he0 f hfc (Or.inr ⟨hf1, hf0⟩)

/-- Helper: OmegaV cardinality formula (avoids unfolding OmegaV in proofs). -/
private lemma card_OmegaV_eq {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (P : TreePattern a n) :
    Fintype.card (OmegaV H1 H0 P) =
      (P.numRoot + P.numChild) + P.numChild * (H1.v - 1) + P.posH0.card * H0.v := by
  simp only [OmegaV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_H1NonSpec, Fintype.card_coe]
  omega

/-- Bijection between Fin (2^|U|) and the powerset of U. -/
private noncomputable def powerStepEquiv {n : ℕ} (U : Finset (Fin n)) :
    Fin (2 ^ U.card) ≃ {T : Finset (Fin n) // T ∈ U.powerset} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_powerset])).symm

/-- Pattern P_S for realizing a power-set successor y' of a fixed subset U ⊆ Fin n. -/
private noncomputable def powerStepPattern (a n : ℕ) (U : Finset (Fin n)) : TreePattern a n :=
  let eqP := powerStepEquiv U
  let cNode : Fin (2 ^ U.card) → Fin (1 + 2 ^ U.card) := fun c => ⟨1 + c.val, by omega⟩
  { numRoot := 1
    hroot_pos := le_refl 1
    numChild := 2 ^ U.card
    parent := fun _ => ⟨0, Nat.add_pos_left (by omega) _⟩
    parent_lt := fun c => by dsimp only; omega
    U := U
    posH0 := Finset.univ.biUnion fun c : Fin (2 ^ U.card) =>
      (eqP c).val.image (fun u => (cNode c, Sum.inr u))
    posH0_in_U := fun e he u hu => by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
      rcases he with ⟨c, u', hu', rfl⟩
      cases hu
      exact Finset.mem_powerset.mp (eqP c).property hu'
    posH0_ne := fun e he h => by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
      rcases he with ⟨c, u', _, rfl⟩
      cases h
    forbH1 := {⟨0, Nat.add_pos_left (by omega) _⟩}
    forbH0 := Finset.univ.biUnion fun c : Fin (2 ^ U.card) =>
      (U \ (eqP c).val).image (fun u => (cNode c, Sum.inr u))
    forbH0_in_U := fun e he u hu => by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
      rcases he with ⟨c, u', hu', rfl⟩
      cases hu
      exact (Finset.mem_sdiff.mp hu').1
    forbH0_ne := fun e he h => by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
      rcases he with ⟨c, u', _, rfl⟩
      cases h
    forbH0_disj := fun e he => by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
      rcases he with ⟨c, u', hu', rfl⟩
      refine ⟨?_, trivial⟩
      intro hmem
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hmem
      rcases hmem with ⟨c', u'', hu'', heq⟩
      have h1 : cNode c' = cNode c := congrArg Prod.fst heq
      have h2 : u'' = u' := Sum.inr.inj (congrArg Prod.snd heq)
      have hcc : c' = c := Fin.ext (by
        have hv := congrArg Fin.val h1; dsimp only [cNode] at hv; omega)
      subst hcc; subst h2
      exact (Finset.mem_sdiff.mp hu').2 hu''
    girth_gt := fun e he q hq => by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
      rcases he with ⟨c, u', _, rfl⟩
      cases hq }

private lemma powerStepPattern_posH0_card_le (a n : ℕ) (U : Finset (Fin n)) :
    (powerStepPattern a n U).posH0.card ≤ 2 ^ U.card * U.card := by
  classical
  dsimp only [powerStepPattern]
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ c : Fin (2 ^ U.card), ((powerStepEquiv U c).val.image _).card
      ≤ ∑ _c : Fin (2 ^ U.card), U.card := Finset.sum_le_sum fun c _ =>
        le_trans Finset.card_image_le
          (Finset.card_le_card (Finset.mem_powerset.mp (powerStepEquiv U c).property))
    _ = 2 ^ U.card * U.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma powerStepPattern_forbH0_card_le (a n : ℕ) (U : Finset (Fin n)) :
    (powerStepPattern a n U).forbH0.card ≤ 2 ^ U.card * U.card := by
  classical
  dsimp only [powerStepPattern]
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ c : Fin (2 ^ U.card), ((U \ (powerStepEquiv U c).val).image _).card
      ≤ ∑ _c : Fin (2 ^ U.card), U.card := Finset.sum_le_sum fun c _ =>
        le_trans Finset.card_image_le (Finset.card_le_card Finset.sdiff_subset)
    _ = 2 ^ U.card * U.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma powerStepPattern_realize {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (U : Finset (Fin n)) (E_U S : Finset (Sym2 (Fin n)))
    (hreal : RealizePattern H1 H0 (powerStepPattern a n U) E_U S) :
    ∃ y' : Fin n, IsPowerStepOn H1 H0 (mkGraph (E_U ∪ S)) U y' := by
  let P := powerStepPattern a n U
  let eqP := powerStepEquiv U
  rcases hreal with ⟨φ, hdisj, hsub, hforb1, hforb0⟩
  let G := mkGraph (E_U ∪ S)
  let root0 : Fin (P.numRoot + P.numChild) := ⟨0, Nat.add_pos_left P.hroot_pos _⟩
  have hroot0_mem : root0 ∈ P.forbH1 := Finset.mem_singleton.mpr rfl
  have hR1_iff : ∀ v : Fin n, R1 H1 G (φ (.inl root0)) v ↔
      ∃ c : Fin P.numChild, v = φ (.inl (P.childIdx c)) := fun v => by
    rw [realize_R1_forbH1_iff hsub hforb1 hroot0_mem v]
    exact ⟨fun ⟨c, _, hv⟩ => ⟨c, hv⟩, fun ⟨c, hv⟩ => ⟨c, rfl, hv⟩⟩
  have hE_iff : ∀ (c : Fin (2 ^ U.card)) (u : Fin n), u ∈ U →
      (EStar H0 G (φ (.inl (P.childIdx c))) u ↔ u ∈ (eqP c).val) := by
    intro c u huU
    by_cases hu : u ∈ (eqP c).val
    · refine ⟨fun _ => hu, fun _ => ?_⟩
      have hpos : (P.childIdx c, Sum.inr u) ∈ P.posH0 := by
        change ((⟨1 + c.val, by omega⟩ : Fin (1 + 2 ^ U.card)), Sum.inr u) ∈
          Finset.univ.biUnion fun c' : Fin (2 ^ U.card) =>
            (eqP c').val.image (fun u' => ((⟨1 + c'.val, by omega⟩ : Fin (1 + 2 ^ U.card)), Sum.inr u'))
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨c, u, hu, rfl⟩
      exact realize_EStar_posH0 hsub hpos
    · refine ⟨fun hE => ?_, fun h => (hu h).elim⟩
      have hforb : (P.childIdx c, Sum.inr u) ∈ P.forbH0 := by
        change ((⟨1 + c.val, by omega⟩ : Fin (1 + 2 ^ U.card)), Sum.inr u) ∈
          Finset.univ.biUnion fun c' : Fin (2 ^ U.card) =>
            (U \ (eqP c').val).image (fun u' => ((⟨1 + c'.val, by omega⟩ : Fin (1 + 2 ^ U.card)), Sum.inr u'))
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨c, u, Finset.mem_sdiff.mpr ⟨huU, hu⟩, rfl⟩
      exact (realize_not_EStar_forbH0 hforb0 hforb hE).elim
  refine ⟨φ (.inl root0), ?_, ?_, ?_⟩
  · intro z1 z2 hz1 hz2 hne
    rcases (hR1_iff z1).mp hz1 with ⟨c1, rfl⟩
    rcases (hR1_iff z2).mp hz2 with ⟨c2, rfl⟩
    have hcne : c1 ≠ c2 := fun h => hne (by rw [h])
    have hTne : (eqP c1).val ≠ (eqP c2).val := fun h => hcne (eqP.injective (Subtype.ext h))
    have hex : ∃ u : Fin n, ¬(u ∈ (eqP c1).val ↔ u ∈ (eqP c2).val) := by
      by_contra hall; push Not at hall
      exact hTne (Finset.ext hall)
    rcases hex with ⟨u, hdiff⟩
    have huU : u ∈ U := by
      by_cases h1 : u ∈ (eqP c1).val
      · exact Finset.mem_powerset.mp (eqP c1).property h1
      · have h2 : u ∈ (eqP c2).val := by tauto
        exact Finset.mem_powerset.mp (eqP c2).property h2
    exact ⟨u, huU, by rw [hE_iff c1 u huU, hE_iff c2 u huU]; exact hdiff⟩
  · let c0 : Fin (2 ^ U.card) := eqP.symm ⟨∅, Finset.empty_mem_powerset U⟩
    refine ⟨φ (.inl (P.childIdx c0)), realize_R1_child hsub c0, fun u huU => ?_⟩
    rw [hE_iff c0 u huU]
    have h0 : (eqP c0).val = ∅ := congrArg Subtype.val (eqP.apply_symm_apply _)
    rw [h0]; exact Finset.notMem_empty u
  · intro z u0 hzR hu0U
    rcases (hR1_iff z).mp hzR with ⟨c, rfl⟩
    have hmem_ins : insert u0 (eqP c).val ∈ U.powerset :=
      Finset.mem_powerset.mpr (Finset.insert_subset hu0U (Finset.mem_powerset.mp (eqP c).property))
    let c' : Fin (2 ^ U.card) := eqP.symm ⟨insert u0 (eqP c).val, hmem_ins⟩
    have hT' : (eqP c').val = insert u0 (eqP c).val := congrArg Subtype.val (eqP.apply_symm_apply _)
    refine ⟨φ (.inl (P.childIdx c')), realize_R1_child hsub c', ?_, ?_⟩
    · rw [hE_iff c' u0 hu0U, hT']; exact Finset.mem_insert_self u0 _
    · intro u huU hune
      rw [hE_iff c' u huU, hE_iff c u huU, hT', Finset.mem_insert]
      exact ⟨fun h => h.resolve_left hune, Or.inr⟩

/-- Event E2: every subset U of size ≤ tower (h - 1) has a power-set successor y' with
failure probability ≤ 1 / 12 for all sufficiently large h. -/
private lemma prob_universalNextLevel (hH3 : H3) (hH4 : H4) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (hIso : GraphIso H1 H0) :
    ∃ H2 : ℕ, 2 ≤ H2 ∧ ∀ h : ℕ, H2 ≤ h →
      let n := nSeq h
      let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
      bernoulliProb (offDiagPairs n) p
        (fun S => ∃ U : Finset (Fin n), U.card ≤ tower (h - 1) ∧
          ¬∃ y' : Fin n, IsPowerStepOn H1 H0 (mkGraph S) U y') ≤ 1 / 12 := by
  classical
  obtain ⟨N0, hN0⟩ := prob_realizePattern_fail_le hH3 hH4 ha hab H1 H0 hIso
  let Csz : ℕ := 2 * (H1.v + H0.v + 5)
  refine ⟨max 4 (max N0 (2 * Csz + 10)), by omega, fun h hh => ?_⟩
  intro n p
  have hn_ge_N0 : N0 ≤ n := le_trans (le_trans (by omega : N0 ≤ h) (by have := tower_ge_succ h; omega : h ≤ tower h)) (nSeq_ge_tower h)
  have hn_one : 1 ≤ n := le_trans (tower_pos h) (nSeq_ge_tower h)
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn_one
  have htw_ge : 2 * Csz + 10 ≤ tower h := le_trans (by omega) (tower_ge_succ h)
  have hq_ge : (1 / 2 : ℝ) * (tower h : ℝ) ^ 3 ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := q_nSeq_ge h
  set K := tower (h - 1)
  have h2K_eq : 2 ^ K = tower h := by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rfl
  have hK_le : K ≤ tower h := tower_strictMono.monotone (Nat.sub_le h 1)
  let Uset : Finset (Finset (Fin n)) :=
    (Finset.Iic K).biUnion (fun k => (Finset.univ : Finset (Fin n)).powersetCard k)
  have hUset_mem : ∀ U : Finset (Fin n), U ∈ Uset ↔ U.card ≤ K := fun U => by
    simp only [Uset, Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨fun ⟨k, hk, hc⟩ => hc ▸ hk, fun hc => ⟨U.card, hc, rfl⟩⟩
  have hUset_card : Uset.card ≤ (K + 1) * n ^ K := by
    calc Uset.card ≤ ∑ k ∈ Finset.Iic K, ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.Iic K, n ^ K := Finset.sum_le_sum fun k hk => by
          have hk_le : k ≤ K := Finset.mem_Iic.mp hk
          calc ((Finset.univ : Finset (Fin n)).powersetCard k).card
              ≤ (Finset.univ : Finset (Fin n)).card ^ k := card_powersetCard_le_pow _ _
            _ = n ^ k := by rw [Finset.card_univ, Fintype.card_fin]
            _ ≤ n ^ K := Nat.pow_le_pow_right (by omega) hk_le
      _ = (Finset.Iic K).card * n ^ K := by rw [Finset.sum_const, smul_eq_mul]
      _ = (K + 1) * n ^ K := by rw [Nat.card_Iic]
  have hper_U : ∀ U ∈ Uset,
      bernoulliProb (offDiagPairs n) p (fun S => ¬∃ y' : Fin n, IsPowerStepOn H1 H0 (mkGraph S) U y') ≤
      Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) := by
    intro U hU
    have hUc : U.card ≤ K := (hUset_mem U).mp hU
    have h2Uc : 2 ^ U.card ≤ tower h := by
      rw [← h2K_eq]; exact Nat.pow_le_pow_right (by norm_num) hUc
    let P := powerStepPattern a n U
    let Upairs : Finset (Sym2 (Fin n)) := (offDiagPairs n).filter (fun e => ∀ w ∈ e, w ∈ U)
    have hpart_eq : Upairs ∪ freeEdges n U = offDiagPairs n := by
      ext e; simp only [Upairs, freeEdges, Finset.mem_union, Finset.mem_filter]; tauto
    have hpart_disj : Disjoint Upairs (freeEdges n U) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Upairs, freeEdges, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hpos_le : P.posH0.card ≤ (tower h) ^ 2 :=
      (powerStepPattern_posH0_card_le a n U).trans
        ((Nat.mul_le_mul h2Uc (hUc.trans hK_le)).trans_eq (sq _).symm)
    have hforb0_le : P.forbH0.card ≤ (tower h) ^ 2 :=
      (powerStepPattern_forbH0_card_le a n U).trans
        ((Nat.mul_le_mul h2Uc (hUc.trans hK_le)).trans_eq (sq _).symm)
    have htw_pos : 1 ≤ tower h := tower_pos h
    have htw_le_sq : tower h ≤ (tower h) ^ 2 := by nlinarith only [htw_pos]
    have hCsz_dom : (Csz : ℝ) * (tower h : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
      have h1 : (2 * Csz : ℝ) ≤ (tower h : ℝ) := by exact_mod_cast (by omega : 2 * Csz ≤ tower h)
      have hsq_nn : (0 : ℝ) ≤ (tower h : ℝ) ^ 2 := sq_nonneg _
      have h2 : (Csz : ℝ) * (tower h : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (tower h : ℝ) ^ 3 := by
        have hm := mul_le_mul_of_nonneg_right h1 hsq_nn
        have : (tower h : ℝ) * (tower h : ℝ) ^ 2 = (tower h : ℝ) ^ 3 := by ring
        linarith only [hm, this]
      exact h2.trans hq_ge
    have hvP_nat : Fintype.card (OmegaV H1 H0 P) ≤ Csz * (tower h) ^ 2 := by
      rw [card_OmegaV_eq]
      change (1 + 2 ^ U.card) + 2 ^ U.card * (H1.v - 1) + P.posH0.card * H0.v ≤ Csz * (tower h) ^ 2
      have h3 : 2 ^ U.card * (H1.v - 1) ≤ (tower h) ^ 2 * H1.v :=
        Nat.mul_le_mul (h2Uc.trans htw_le_sq) (Nat.sub_le H1.v 1)
      have h4 : P.posH0.card * H0.v ≤ (tower h) ^ 2 * H0.v := Nat.mul_le_mul_right H0.v hpos_le
      have h5 : 1 + 2 ^ U.card ≤ 2 * (tower h) ^ 2 := by omega
      have h6 : 2 * (tower h) ^ 2 + (tower h) ^ 2 * H1.v + (tower h) ^ 2 * H0.v ≤ Csz * (tower h) ^ 2 := by
        have hC : 2 + H1.v + H0.v ≤ Csz := by dsimp only [Csz]; omega
        calc 2 * (tower h) ^ 2 + (tower h) ^ 2 * H1.v + (tower h) ^ 2 * H0.v
            = (2 + H1.v + H0.v) * (tower h) ^ 2 := by ring
          _ ≤ Csz * (tower h) ^ 2 := Nat.mul_le_mul_right _ hC
      omega
    have hvP_le : (Fintype.card (OmegaV H1 H0 P) : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
      have hr : (Fintype.card (OmegaV H1 H0 P) : ℝ) ≤ (Csz : ℝ) * (tower h : ℝ) ^ 2 := by
        exact_mod_cast hvP_nat
      exact hr.trans hCsz_dom
    have hU_le : (P.U.card : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
      have hnat : P.U.card ≤ Csz * (tower h) ^ 2 := by
        have hC1 : 1 ≤ Csz := by dsimp only [Csz]; omega
        have h1 : P.U.card ≤ (tower h) ^ 2 := (hUc.trans hK_le).trans htw_le_sq
        exact h1.trans (Nat.le_mul_of_pos_left _ hC1)
      exact (by exact_mod_cast hnat : (P.U.card : ℝ) ≤ (Csz : ℝ) * (tower h : ℝ) ^ 2).trans hCsz_dom
    have hmu_le : ((P.forbH1.card + 2 * P.forbH0.card : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
      have hf1 : P.forbH1.card = 1 := Finset.card_singleton _
      have hnat : P.forbH1.card + 2 * P.forbH0.card ≤ Csz * (tower h) ^ 2 := by
        have hC3 : 3 ≤ Csz := by dsimp only [Csz]; omega
        have h1 : 1 + 2 * (tower h) ^ 2 ≤ 3 * (tower h) ^ 2 := by omega
        have h2 : 3 * (tower h) ^ 2 ≤ Csz * (tower h) ^ 2 := Nat.mul_le_mul_right _ hC3
        omega
      exact (by exact_mod_cast hnat : ((P.forbH1.card + 2 * P.forbH0.card : ℕ) : ℝ) ≤ (Csz : ℝ) * (tower h : ℝ) ^ 2).trans hCsz_dom
    rw [← hpart_eq]
    refine bernoulliProb_partition_le Upairs (freeEdges n U) hpart_disj hp0 hp1 _ _ fun E_U hEU => ?_
    have hEU_in : ∀ e ∈ E_U, ∀ w ∈ e, w ∈ P.U := fun e he => (Finset.mem_filter.mp (hEU he)).2
    have hmono : bernoulliProb (freeEdges n U) p
        (fun S2 => ¬∃ y' : Fin n, IsPowerStepOn H1 H0 (mkGraph (E_U ∪ S2)) U y') ≤
        bernoulliProb (freeEdges n P.U) p (fun S2 => ¬RealizePattern H1 H0 P E_U S2) :=
      bernoulliProb_mono (freeEdges n U) hp0 hp1 fun S2 _ hno hreal =>
        hno (powerStepPattern_realize H1 H0 U E_U S2 hreal)
    exact hmono.trans (hN0 n hn_ge_N0 P E_U hEU_in hvP_le hU_le hmu_le)
  have hfinal : ((K + 1) * n ^ K : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) ≤ 1 / 12 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_one
    have hlog_ge : (1 / 2 : ℝ) * (tower h : ℝ) ^ 12 ≤ Real.log (n : ℝ) := log_nSeq_ge h
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      have htw1 : (1 : ℝ) ≤ (tower h : ℝ) := by exact_mod_cast tower_pos h
      have hpow : (1 : ℝ) ≤ (tower h : ℝ) ^ 12 := one_le_pow₀ htw1
      linarith only [hlog_ge, hpow]
    have hK1_le_n : ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : K + 1 ≤ tower h := by
        have hlt : tower (h - 1) < tower h := by
          obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
          exact tower_lt_succ k
        omega
      exact_mod_cast h1.trans (nSeq_ge_tower h)
    have hcoeff_le : ((K + 1) * n ^ K : ℝ) ≤ Real.exp (((K + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      have hpow_eq : (n : ℝ) ^ (K + 1) = Real.exp (((K + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hn_pos]
      calc ((K + 1) * n ^ K : ℝ) = ((K + 1 : ℕ) : ℝ) * (n : ℝ) ^ K := by push_cast; rfl
        _ ≤ (n : ℝ) * (n : ℝ) ^ K := mul_le_mul_of_nonneg_right hK1_le_n (pow_nonneg hn_pos.le K)
        _ = (n : ℝ) ^ (K + 1) := (pow_succ' _ K).symm
        _ = Real.exp (((K + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := hpow_eq
    have h54_eq : (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4) =
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) * Real.log (n : ℝ) := by
      have h1 : (5 : ℝ) / 4 = (1 : ℝ) / 4 + 1 := by norm_num
      rw [h1, Real.rpow_add hlog_pos, Real.rpow_one]
    have hexp_le : ((K + 1 : ℕ) : ℝ) * Real.log (n : ℝ) + -8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4) ≤ -4 := by
      rw [h54_eq]
      have hK1_tw : ((K + 1 : ℕ) : ℝ) ≤ (tower h : ℝ) := by
        have hlt : tower (h - 1) < tower h := by
          obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
          exact tower_lt_succ k
        exact_mod_cast (by omega : K + 1 ≤ tower h)
      have htw2 : (2 : ℝ) ≤ (tower h : ℝ) := by exact_mod_cast (by omega : 2 ≤ tower h)
      have htw3 : (tower h : ℝ) ≤ (tower h : ℝ) ^ 3 := by
        have h1 : (tower h : ℝ) ^ 1 ≤ (tower h : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith only [htw2]) (by omega)
        simpa only [pow_one] using h1
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have h12 : (2 : ℝ) ^ 12 ≤ (tower h : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) htw2 12
        linarith only [hlog_ge, h12]
      have h8q : 4 * (tower h : ℝ) ^ 3 ≤ 8 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by linarith only [hq_ge]
      have hprod : 4 * (tower h : ℝ) ^ 3 * Real.log (n : ℝ) ≤
          8 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right h8q hlog_pos.le
      have hK_prod : ((K + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (tower h : ℝ) ^ 3 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (hK1_tw.trans htw3) hlog_pos.le
      have htw3_ge : (8 : ℝ) ≤ (tower h : ℝ) ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (tower h : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) htw2 3
      nlinarith only [hprod, hK_prod, htw3_ge, hlog1]
    have hexp_neg4 : Real.exp (-4) ≤ 1 / 12 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (16 : ℝ) ≤ Real.exp 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hinv : Real.exp (-4) ≤ 1 / 16 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h4
      linarith only [hinv]
    calc ((K + 1) * n ^ K : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4))
        ≤ Real.exp (((K + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le
      _ = Real.exp (((K + 1 : ℕ) : ℝ) * Real.log (n : ℝ) + -8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr hexp_le
      _ ≤ 1 / 12 := hexp_neg4
  calc bernoulliProb (offDiagPairs n) p
        (fun S => ∃ U : Finset (Fin n), U.card ≤ K ∧ ¬∃ y' : Fin n, IsPowerStepOn H1 H0 (mkGraph S) U y')
      = bernoulliProb (offDiagPairs n) p
          (fun S => ∃ U ∈ Uset, ¬∃ y' : Fin n, IsPowerStepOn H1 H0 (mkGraph S) U y') :=
        bernoulliProb_congr _ _ fun S _ => by simp only [hUset_mem]
    _ ≤ ∑ U ∈ Uset, bernoulliProb (offDiagPairs n) p
          (fun S => ¬∃ y' : Fin n, IsPowerStepOn H1 H0 (mkGraph S) U y') :=
        bernoulliProb_exists_le _ hp0 hp1 Uset _
    _ ≤ ∑ _U ∈ Uset, Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) :=
        Finset.sum_le_sum hper_U
    _ = (Uset.card : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((K + 1) * n ^ K : ℝ) * Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hUset_card) (Real.exp_pos _).le
    _ ≤ 1 / 12 := hfinal

/-- Leaf-level index decoder for towerPrefix. -/
private def leafLevel : ∀ (m r : ℕ), r < towerPrefix m → Fin m
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | m + 1, r, hr =>
    if hlt : r < towerPrefix m then (leafLevel m r hlt).castSucc else Fin.last m

private lemma leafLevel_bounds : ∀ (m r : ℕ) (hr : r < towerPrefix m),
    towerPrefix (leafLevel m r hr).val ≤ r ∧ r < towerPrefix ((leafLevel m r hr).val + 1)
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | m + 1, r, hr => by
    unfold leafLevel
    split_ifs with hlt
    · simpa only [Fin.val_castSucc] using leafLevel_bounds m r hlt
    · exact ⟨Nat.le_of_not_lt hlt, hr⟩

private lemma leafLevel_add (m : ℕ) (t : Fin m) (k : Fin (tower t.val))
    (hr : towerPrefix t.val + k.val < towerPrefix m) :
    leafLevel m (towerPrefix t.val + k.val) hr = t := by
  have hb := leafLevel_bounds m (towerPrefix t.val + k.val) hr
  set t' := leafLevel m (towerPrefix t.val + k.val) hr
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : towerPrefix (t'.val + 1) ≤ towerPrefix t.val := towerPrefix_mono (by omega)
    omega
  · have h1 : towerPrefix (t.val + 1) ≤ towerPrefix t'.val := towerPrefix_mono (by omega)
    have h2 : towerPrefix (t.val + 1) = towerPrefix t.val + tower t.val := rfl
    have hk := k.isLt
    omega

/-- Structural helpers for the tower pattern P_tower of height h. -/
private def towerL (a : ℕ) : ℕ := 3 * a + 10
private def towerNumChild (a h : ℕ) : ℕ := (h + 1) * towerL a + towerPrefix (h + 1)
private def towerXIdx (a h : ℕ) : Fin (2 + towerNumChild a h) := ⟨0, by omega⟩
private def towerWIdx (a h : ℕ) : Fin (2 + towerNumChild a h) := ⟨1, by omega⟩

private def towerChainChild (a h : ℕ) (t : Fin (h + 1)) (j : Fin (towerL a)) : Fin (towerNumChild a h) :=
  ⟨t.val * towerL a + j.val, by
    have h1 : (t.val + 1) * towerL a ≤ (h + 1) * towerL a := Nat.mul_le_mul_right _ (by omega)
    have h2 : t.val * towerL a + j.val < (t.val + 1) * towerL a := by
      have hj := j.isLt; rw [add_mul, one_mul]; omega
    dsimp only [towerNumChild]; omega⟩

private def towerChainNode (a h : ℕ) (t : Fin (h + 1)) (j : Fin (towerL a)) : Fin (2 + towerNumChild a h) :=
  ⟨2 + (towerChainChild a h t j).val, by omega⟩

private def towerYNode (a h : ℕ) (t : Fin (h + 1)) : Fin (2 + towerNumChild a h) :=
  towerChainNode a h t ⟨towerL a - 1, by dsimp only [towerL]; omega⟩

private def towerLeafChild (a h : ℕ) (t : Fin (h + 1)) (k : Fin (tower t.val)) : Fin (towerNumChild a h) :=
  ⟨(h + 1) * towerL a + towerPrefix t.val + k.val, by
    have h1 : towerPrefix (t.val + 1) ≤ towerPrefix (h + 1) := towerPrefix_mono (by omega)
    have h2 : towerPrefix (t.val + 1) = towerPrefix t.val + tower t.val := rfl
    have hk := k.isLt
    dsimp only [towerNumChild]; omega⟩

private def towerLeafNode (a h : ℕ) (t : Fin (h + 1)) (k : Fin (tower t.val)) : Fin (2 + towerNumChild a h) :=
  ⟨2 + (towerLeafChild a h t k).val, by omega⟩

private def towerParent (a h : ℕ) (c : Fin (towerNumChild a h)) : Fin (2 + towerNumChild a h) :=
  if hlt : c.val < (h + 1) * towerL a then
    if c.val % towerL a = 0 then towerXIdx a h
    else ⟨2 + c.val - 1, by omega⟩
  else
    let t := leafLevel (h + 1) (c.val - (h + 1) * towerL a) (by
      have hc := c.isLt; dsimp only [towerNumChild] at hc; omega)
    towerYNode a h t

private lemma towerParent_lt (a h : ℕ) (c : Fin (towerNumChild a h)) :
    (towerParent a h c).val < 2 + c.val := by
  unfold towerParent
  split_ifs with hlt hmod
  · dsimp only [towerXIdx]; omega
  · have hc0 : c.val ≠ 0 := by intro hz; simp [hz] at hmod
    dsimp only; omega
  · dsimp only [towerYNode, towerChainNode, towerChainChild]
    set t := leafLevel (h + 1) (c.val - (h + 1) * towerL a) _
    have h1 : (t.val + 1) * towerL a ≤ (h + 1) * towerL a := Nat.mul_le_mul_right _ (by omega)
    have hL : 1 ≤ towerL a := by dsimp only [towerL]; omega
    have h2 : t.val * towerL a + (towerL a - 1) < (t.val + 1) * towerL a := by
      rw [add_mul, one_mul]; omega
    omega

private lemma towerParent_ne_W (a h : ℕ) (c : Fin (towerNumChild a h)) :
    towerParent a h c ≠ towerWIdx a h := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [towerWIdx] at hv
  unfold towerParent at hv
  split_ifs at hv with hlt hmod
  · dsimp only [towerXIdx] at hv; omega
  · have hc0 : 1 ≤ c.val := by
      by_contra h0
      have hc_eq : c.val = 0 := by omega
      simp [hc_eq] at hmod
    dsimp only at hv; omega
  · dsimp only [towerYNode, towerChainNode, towerChainChild] at hv; omega

private lemma towerParent_chain (a h : ℕ) (t : Fin (h + 1)) (j : Fin (towerL a)) :
    towerParent a h (towerChainChild a h t j) =
      if hj : j.val = 0 then towerXIdx a h
      else towerChainNode a h t ⟨j.val - 1, by omega⟩ := by
  have hlt : (towerChainChild a h t j).val < (h + 1) * towerL a := by
    dsimp only [towerChainChild]
    have h1 : (t.val + 1) * towerL a ≤ (h + 1) * towerL a := Nat.mul_le_mul_right _ (by omega)
    have h2 : t.val * towerL a + j.val < (t.val + 1) * towerL a := by
      have hj := j.isLt; rw [add_mul, one_mul]; omega
    omega
  have hmod : (towerChainChild a h t j).val % towerL a = j.val := by
    dsimp only [towerChainChild]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  unfold towerParent
  rw [dif_pos hlt, hmod]
  split_ifs with hj
  · rfl
  · apply Fin.ext; dsimp only [towerChainNode, towerChainChild]; omega

private lemma towerParent_leaf (a h : ℕ) (t : Fin (h + 1)) (k : Fin (tower t.val)) :
    towerParent a h (towerLeafChild a h t k) = towerYNode a h t := by
  have hge : ¬((towerLeafChild a h t k).val < (h + 1) * towerL a) := by
    dsimp only [towerLeafChild]; omega
  unfold towerParent
  rw [dif_neg hge]
  dsimp only
  congr 1
  have hsub : (towerLeafChild a h t k).val - (h + 1) * towerL a = towerPrefix t.val + k.val := by
    dsimp only [towerLeafChild]; omega
  have hbound : towerPrefix t.val + k.val < towerPrefix (h + 1) := by
    have h1 : towerPrefix (t.val + 1) ≤ towerPrefix (h + 1) := towerPrefix_mono (by omega)
    have h2 : towerPrefix (t.val + 1) = towerPrefix t.val + tower t.val := rfl
    have hk := k.isLt; omega
  have heq : leafLevel (h + 1) ((towerLeafChild a h t k).val - (h + 1) * towerL a)
      (by rw [hsub]; exact hbound) = leafLevel (h + 1) (towerPrefix t.val + k.val) hbound := by
    congr 1
  exact heq.trans (leafLevel_add (h + 1) t k hbound)

/-- Depth and branch functions on Fin (2 + towerNumChild a h) for the 1-Lipschitz potential proof of girth_gt. -/
private def towerDepth (a h : ℕ) (v : Fin (2 + towerNumChild a h)) : ℕ :=
  if v.val < 2 then 0
  else if v.val < 2 + (h + 1) * towerL a then (v.val - 2) % towerL a + 1
  else towerL a + 1

private def towerBranch (a h : ℕ) (v : Fin (2 + towerNumChild a h)) : Option (Fin (h + 1)) :=
  if h2 : v.val < 2 then none
  else if hc : v.val < 2 + (h + 1) * towerL a then
    some ⟨(v.val - 2) / towerL a, by
      have hL : 0 < towerL a := by dsimp only [towerL]; omega
      exact (Nat.div_lt_iff_lt_mul hL).mpr (by omega)⟩
  else
    some (leafLevel (h + 1) (v.val - 2 - (h + 1) * towerL a) (by
      have hv := v.isLt; dsimp only [towerNumChild] at hv; omega))

private def towerPot (a h : ℕ) (t1 : Fin (h + 1)) (v : Fin (2 + towerNumChild a h)) : ℤ :=
  if towerBranch a h v = some t1 then -(towerDepth a h v : ℤ) else (towerDepth a h v : ℤ)

private lemma towerPot_step (a h : ℕ) (t1 : Fin (h + 1)) (c : Fin (towerNumChild a h)) :
    |towerPot a h t1 (towerParent a h c) - towerPot a h t1 ⟨2 + c.val, by omega⟩| ≤ 1 := by
  have hL : 1 ≤ towerL a := by dsimp only [towerL]; omega
  set ch : Fin (2 + towerNumChild a h) := ⟨2 + c.val, by omega⟩
  unfold towerParent
  split_ifs with hlt hmod
  · -- parent = towerXIdx (depth 0, pot 0), child = chain step 0 (depth 1, pot ±1)
    have hp : towerPot a h t1 (towerXIdx a h) = 0 := by
      simp [towerPot, towerDepth, towerXIdx]
    have hcd : towerDepth a h ch = 1 := by
      simp only [towerDepth, ch]
      rw [if_neg (by omega), if_pos (by omega)]
      simp [hmod]
    rw [hp]; unfold towerPot; rw [hcd]
    split_ifs <;> norm_num
  · -- parent = ⟨2 + c - 1, _⟩, child = ⟨2 + c, _⟩, same branch, depth differs by 1
    have hc1 : 1 ≤ c.val := by
      by_contra h0
      have hc_eq : c.val = 0 := by omega
      simp [hc_eq] at hmod
    have hr1 : 1 ≤ c.val % towerL a := by omega
    have hr_lt : c.val % towerL a < towerL a := Nat.mod_lt _ (by omega)
    have hdiv_eq : (c.val - 1) / towerL a = c.val / towerL a := by
      have hdecomp : c.val - 1 = towerL a * (c.val / towerL a) + (c.val % towerL a - 1) := by
        have := Nat.div_add_mod c.val (towerL a); omega
      have hr_div : (c.val % towerL a - 1) / towerL a = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdecomp, Nat.mul_add_div (by omega), hr_div, add_zero]
    have hmod_eq : (c.val - 1) % towerL a = c.val % towerL a - 1 := by
      have hdecomp : c.val - 1 = (c.val / towerL a) * towerL a + (c.val % towerL a - 1) := by
        have := Nat.div_add_mod c.val (towerL a)
        rw [mul_comm] at this; omega
      rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    set pa : Fin (2 + towerNumChild a h) := ⟨2 + c.val - 1, by omega⟩
    have hbr_eq : towerBranch a h pa = towerBranch a h ch := by
      unfold towerBranch
      rw [dif_neg (by dsimp only [pa]; omega), dif_pos (by dsimp only [pa]; omega),
          dif_neg (by dsimp only [ch]; omega), dif_pos (by dsimp only [ch]; omega)]
      congr 1; apply Fin.ext
      dsimp only [pa, ch]
      have hsub1 : 2 + c.val - 1 - 2 = c.val - 1 := by omega
      have hsub2 : 2 + c.val - 2 = c.val := by omega
      rw [hsub1, hsub2, hdiv_eq]
    have hdp : towerDepth a h pa = c.val % towerL a := by
      unfold towerDepth
      rw [if_neg (by dsimp only [pa]; omega), if_pos (by dsimp only [pa]; omega)]
      dsimp only [pa]
      have hsub1 : 2 + c.val - 1 - 2 = c.val - 1 := by omega
      rw [hsub1, hmod_eq]; omega
    have hdc : towerDepth a h ch = c.val % towerL a + 1 := by
      unfold towerDepth
      rw [if_neg (by dsimp only [ch]; omega), if_pos (by dsimp only [ch]; omega)]
      dsimp only [ch]
      have hsub2 : 2 + c.val - 2 = c.val := by omega
      rw [hsub2]
    unfold towerPot; rw [hbr_eq, hdp, hdc]
    split_ifs <;> (push_cast; rw [abs_le]; constructor <;> omega)
  · -- parent = towerYNode t (depth L, branch some t), child = leaf (depth L+1, branch some t)
    set t := leafLevel (h + 1) (c.val - (h + 1) * towerL a) _
    have hy_lt : (towerYNode a h t).val < 2 + (h + 1) * towerL a := by
      dsimp only [towerYNode, towerChainNode, towerChainChild]
      have h1 : (t.val + 1) * towerL a ≤ (h + 1) * towerL a := Nat.mul_le_mul_right _ (by omega)
      have h2 : t.val * towerL a + (towerL a - 1) < (t.val + 1) * towerL a := by
        rw [add_mul, one_mul]; omega
      omega
    have hbr_pa : towerBranch a h (towerYNode a h t) = some t := by
      unfold towerBranch
      rw [dif_neg (by dsimp only [towerYNode, towerChainNode, towerChainChild]; omega), dif_pos hy_lt]
      congr 1; apply Fin.ext
      dsimp only [towerYNode, towerChainNode, towerChainChild]
      have hsub : 2 + (t.val * towerL a + (towerL a - 1)) - 2 = towerL a * t.val + (towerL a - 1) := by
        rw [mul_comm]; omega
      rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hbr_ch : towerBranch a h ch = some t := by
      unfold towerBranch
      rw [dif_neg (by dsimp only [ch]; omega), dif_neg (by dsimp only [ch]; omega)]
      congr 1
      dsimp only [ch, t]
      congr 1; omega
    have hdp : towerDepth a h (towerYNode a h t) = towerL a := by
      unfold towerDepth
      rw [if_neg (by dsimp only [towerYNode, towerChainNode, towerChainChild]; omega), if_pos hy_lt]
      dsimp only [towerYNode, towerChainNode, towerChainChild]
      have hsub : 2 + (t.val * towerL a + (towerL a - 1)) - 2 = t.val * towerL a + (towerL a - 1) := by omega
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hdc : towerDepth a h ch = towerL a + 1 := by
      unfold towerDepth
      rw [if_neg (by dsimp only [ch]; omega), if_neg (by dsimp only [ch]; omega)]
    unfold towerPot; rw [hbr_pa, hbr_ch, hdp, hdc]
    split_ifs <;> (push_cast; rw [abs_le]; constructor <;> omega)

private lemma towerGraph_walk_pot_le (a h : ℕ) (t1 : Fin (h + 1))
    {u v : Fin (2 + towerNumChild a h)}
    (w : (SimpleGraph.fromRel (fun x y : Fin (2 + towerNumChild a h) =>
      ∃ c : Fin (towerNumChild a h), x = towerParent a h c ∧ y = ⟨2 + c.val, by omega⟩)).Walk u v) :
    towerPot a h t1 v - towerPot a h t1 u ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons x y z hadj w' ih =>
    have hstep : towerPot a h t1 y - towerPot a h t1 x ≤ 1 := by
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      · have h := abs_le.mp (towerPot_step a h t1 c); omega
      · have h := abs_le.mp (towerPot_step a h t1 c); omega
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma towerLeafNode_branch (a h : ℕ) (t : Fin (h + 1)) (k : Fin (tower t.val)) :
    towerBranch a h (towerLeafNode a h t k) = some t := by
  unfold towerBranch
  rw [dif_neg (by dsimp only [towerLeafNode, towerLeafChild]; omega),
      dif_neg (by dsimp only [towerLeafNode, towerLeafChild]; omega)]
  congr 1
  have hsub : (towerLeafNode a h t k).val - 2 - (h + 1) * towerL a = towerPrefix t.val + k.val := by
    dsimp only [towerLeafNode, towerLeafChild]; omega
  have hbound : towerPrefix t.val + k.val < towerPrefix (h + 1) := by
    have h1 : towerPrefix (t.val + 1) ≤ towerPrefix (h + 1) := towerPrefix_mono (by omega)
    have h2 : towerPrefix (t.val + 1) = towerPrefix t.val + tower t.val := rfl
    have hk := k.isLt; omega
  have heq : leafLevel (h + 1) ((towerLeafNode a h t k).val - 2 - (h + 1) * towerL a)
      (by rw [hsub]; exact hbound) = leafLevel (h + 1) (towerPrefix t.val + k.val) hbound := by
    congr 1
  exact heq.trans (leafLevel_add (h + 1) t k hbound)

private lemma towerLeafNode_depth (a h : ℕ) (t : Fin (h + 1)) (k : Fin (tower t.val)) :
    towerDepth a h (towerLeafNode a h t k) = towerL a + 1 := by
  unfold towerDepth
  rw [if_neg (by dsimp only [towerLeafNode, towerLeafChild]; omega),
      if_neg (by dsimp only [towerLeafNode, towerLeafChild]; omega)]

private lemma towerLeafNode_inj {a h : ℕ} {t1 t2 : Fin (h + 1)}
    {k1 : Fin (tower t1.val)} {k2 : Fin (tower t2.val)}
    (heq : towerLeafNode a h t1 k1 = towerLeafNode a h t2 k2) :
    t1 = t2 ∧ k1.val = k2.val := by
  have hbr : towerBranch a h (towerLeafNode a h t1 k1) = towerBranch a h (towerLeafNode a h t2 k2) :=
    congrArg (towerBranch a h) heq
  rw [towerLeafNode_branch, towerLeafNode_branch] at hbr
  have ht : t1 = t2 := Option.some.inj hbr
  subst ht
  have hv := congrArg Fin.val heq
  dsimp only [towerLeafNode, towerLeafChild] at hv
  exact ⟨rfl, by omega⟩

/-- Power-set bijection Fin (2^m) ≃ Finset (Fin m) for encoding consecutive tower levels. -/
private noncomputable def eqPowFin (m : ℕ) : Fin (2 ^ m) ≃ Finset (Fin m) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_finset, Fintype.card_fin])).symm

/-- The positive H0 edge set for the tower pattern P_tower of height h. -/
private noncomputable def towerPosH0 (a h n : ℕ) :
    Finset (Fin (2 + towerNumChild a h) × (Fin (2 + towerNumChild a h) ⊕ Fin n)) :=
  ((Finset.univ.filter (fun t : Fin (h + 1) => Even t.val)).image
    (fun t => (towerWIdx a h, Sum.inl (towerYNode a h t)))) ∪
  ((Finset.univ : Finset (Fin h)).biUnion fun t : Fin h =>
    (Finset.univ : Finset (Fin (tower (t.val + 1)))).biUnion fun k =>
      (eqPowFin (tower t.val) k).image fun u =>
        (towerLeafNode a h ⟨t.val + 1, by omega⟩ k, Sum.inl (towerLeafNode a h ⟨t.val, by omega⟩ u)))

/-- The forbidden H0 pair set for the tower pattern P_tower of height h. -/
private noncomputable def towerForbH0 (a h n : ℕ) :
    Finset (Fin (2 + towerNumChild a h) × (Fin (2 + towerNumChild a h) ⊕ Fin n)) :=
  ((Finset.univ.filter (fun t : Fin (h + 1) => ¬Even t.val)).image
    (fun t => (towerWIdx a h, Sum.inl (towerYNode a h t)))) ∪
  ((Finset.univ : Finset (Fin h)).biUnion fun t : Fin h =>
    (Finset.univ : Finset (Fin (tower (t.val + 1)))).biUnion fun k =>
      ((eqPowFin (tower t.val) k)ᶜ : Finset (Fin (tower t.val))).image fun u =>
        (towerLeafNode a h ⟨t.val + 1, by omega⟩ k, Sum.inl (towerLeafNode a h ⟨t.val, by omega⟩ u)))

/-- The TreePattern P_tower realizing a ValidTower of exact height h. -/
private noncomputable def towerPattern (a h n : ℕ) : TreePattern a n where
  numRoot := 2
  hroot_pos := by omega
  numChild := towerNumChild a h
  parent := towerParent a h
  parent_lt := towerParent_lt a h
  U := ∅
  posH0 := towerPosH0 a h n
  posH0_in_U := fun e he u hu => by
    simp only [towerPosH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    rcases he with ⟨t, _, rfl⟩ | ⟨t, k, u', _, rfl⟩ <;> cases hu
  posH0_ne := fun e he hEq => by
    simp only [towerPosH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    rcases he with ⟨t, _, rfl⟩ | ⟨t, k, u', _, rfl⟩
    · have hv := congrArg Fin.val (Sum.inl.inj hEq)
      dsimp only [towerYNode, towerChainNode, towerChainChild, towerWIdx] at hv; omega
    · have ⟨ht, _⟩ := towerLeafNode_inj (Sum.inl.inj hEq)
      have hv := congrArg Fin.val ht; dsimp only at hv; omega
  forbH1 := Finset.univ.filter fun v : Fin (2 + towerNumChild a h) =>
    v.val = 0 ∨ (2 ≤ v.val ∧ v.val < 2 + (h + 1) * towerL a)
  forbH0 := towerForbH0 a h n
  forbH0_in_U := fun e he u hu => by
    simp only [towerForbH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    rcases he with ⟨t, _, rfl⟩ | ⟨t, k, u', _, rfl⟩ <;> cases hu
  forbH0_ne := fun e he hEq => by
    simp only [towerForbH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    rcases he with ⟨t, _, rfl⟩ | ⟨t, k, u', _, rfl⟩
    · have hv := congrArg Fin.val (Sum.inl.inj hEq)
      dsimp only [towerYNode, towerChainNode, towerChainChild, towerWIdx] at hv; omega
    · have ⟨ht, _⟩ := towerLeafNode_inj (Sum.inl.inj hEq)
      have hv := congrArg Fin.val ht; dsimp only at hv; omega
  forbH0_disj := fun e he => by
    simp only [towerForbH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    rcases he with ⟨t, hodd, rfl⟩ | ⟨t, k, u', hu', rfl⟩
    · constructor
      · intro hpos
        simp only [towerPosH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hpos
        rcases hpos with ⟨t', hev, heq⟩ | ⟨t', k', u', _, heq⟩
        · have hy := Sum.inl.inj (congrArg Prod.snd heq)
          have hval := congrArg Fin.val hy
          dsimp only [towerYNode, towerChainNode, towerChainChild] at hval
          have ht : t' = t := Fin.ext (by
            have hL : 0 < towerL a := by dsimp only [towerL]; omega
            have hmul : t'.val * towerL a = t.val * towerL a := by omega
            exact Nat.eq_of_mul_eq_mul_right hL hmul)
          subst ht; exact hodd hev
        · have hv := congrArg Fin.val (congrArg Prod.fst heq)
          dsimp only [towerLeafNode, towerLeafChild, towerWIdx] at hv; omega
      · intro hpos
        simp only [towerPosH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hpos
        rcases hpos with ⟨t', _, heq⟩ | ⟨t', k', u', _, heq⟩
        · have hv := congrArg Fin.val (congrArg Prod.fst heq)
          dsimp only [towerYNode, towerChainNode, towerChainChild, towerWIdx] at hv; omega
        · have hv := congrArg Fin.val (Sum.inl.inj (congrArg Prod.snd heq))
          dsimp only [towerLeafNode, towerLeafChild, towerWIdx] at hv; omega
    · constructor
      · intro hpos
        simp only [towerPosH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hpos
        rcases hpos with ⟨t', _, heq⟩ | ⟨t', k', u'', hu'', heq⟩
        · have hv := congrArg Fin.val (congrArg Prod.fst heq)
          dsimp only [towerLeafNode, towerLeafChild, towerWIdx] at hv; omega
        · have h1 := towerLeafNode_inj (congrArg Prod.fst heq)
          have h2 := towerLeafNode_inj (Sum.inl.inj (congrArg Prod.snd heq))
          have ht : t' = t := Fin.ext (by have := congrArg Fin.val h2.1; dsimp only at this; exact this)
          subst ht
          have hk : k' = k := Fin.ext h1.2
          have hu : u'' = u' := Fin.ext h2.2
          subst hk; subst hu
          exact (Finset.mem_compl.mp hu') hu''
      · intro hpos
        simp only [towerPosH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hpos
        rcases hpos with ⟨t', _, heq⟩ | ⟨t', k', u'', _, heq⟩
        · have hv := congrArg Fin.val (congrArg Prod.fst heq)
          dsimp only [towerLeafNode, towerLeafChild, towerWIdx] at hv; omega
        · have h1 := towerLeafNode_inj (congrArg Prod.fst heq)
          have h2 := towerLeafNode_inj (Sum.inl.inj (congrArg Prod.snd heq))
          have hv1 := congrArg Fin.val h1.1
          have hv2 := congrArg Fin.val h2.1
          dsimp only at hv1 hv2; omega
  girth_gt := fun e he q hq w => by
    simp only [towerPosH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    rcases he with ⟨t, _, rfl⟩ | ⟨t, k, u', _, rfl⟩
    · cases hq
      cases w with
      | @cons _ z _ hadj _ =>
        rw [SimpleGraph.fromRel_adj] at hadj
        rcases hadj.2 with ⟨c, hc, _⟩ | ⟨c, _, hc⟩
        · exact (towerParent_ne_W a h c hc.symm).elim
        · have hv := congrArg Fin.val hc; dsimp only [towerWIdx] at hv; omega
    · cases hq
      have hpot := towerGraph_walk_pot_le a h ⟨t.val + 1, by omega⟩ w
      have hp1 : towerPot a h ⟨t.val + 1, by omega⟩ (towerLeafNode a h ⟨t.val + 1, by omega⟩ k) =
          -((towerL a + 1 : ℕ) : ℤ) := by
        unfold towerPot
        rw [towerLeafNode_branch, if_pos rfl, towerLeafNode_depth]
      have hp2 : towerPot a h ⟨t.val + 1, by omega⟩ (towerLeafNode a h ⟨t.val, by omega⟩ u') =
          ((towerL a + 1 : ℕ) : ℤ) := by
        unfold towerPot
        rw [towerLeafNode_branch, if_neg (by intro heq; have := congrArg Fin.val (Option.some.inj heq); dsimp only at this; omega),
            towerLeafNode_depth]
      rw [hp1, hp2] at hpot
      dsimp only [towerL] at hpot
      omega

private lemma freeEdges_empty (n : ℕ) : freeEdges n ∅ = offDiagPairs n := by
  ext e
  simp only [freeEdges, Finset.mem_filter, and_iff_left_iff_imp]
  intro _ hall
  induction e using Sym2.ind with
  | _ u v => exact Finset.notMem_empty u (hall u (by simp))

private lemma towerPattern_realize {a b n h C1 : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (S : Finset (Sym2 (Fin n)))
    (hB1_max : ∀ y : Fin n, (B1 H1 (mkGraph S) y).card ≤ C1 * (Nat.log 2 n + 10))
    (hC1_lt : C1 * (Nat.log 2 n + 10) < tower (h + 1))
    (hreal : RealizePattern H1 H0 (towerPattern a h n) ∅ S) :
    ∃ x w_even y_start y_end : Fin n,
      ValidTower H1 H0 (towerL a) (mkGraph S) x w_even y_start y_end ∧
      (EStar H0 (mkGraph S) w_even y_end ↔ Even h) := by
  let P := towerPattern a h n
  rcases hreal with ⟨φ, hdisj, hsub, hforb1, hforb0⟩
  have hmk : mkGraph (∅ ∪ S) = mkGraph S := by rw [Finset.empty_union]
  rw [hmk] at hforb1 hforb0
  let G := mkGraph S
  have hR1_c : ∀ c : Fin (towerNumChild a h),
      R1 H1 G (φ (.inl (towerParent a h c))) (φ (.inl (P.childIdx c))) := fun c => by
    have := realize_R1_child (E_U := ∅) hsub c
    rwa [Finset.empty_union] at this
  have hR1_forb : ∀ (v : Fin (2 + towerNumChild a h)), v ∈ P.forbH1 → ∀ w : Fin n,
      R1 H1 G (φ (.inl v)) w ↔
        ∃ c : Fin (towerNumChild a h), towerParent a h c = v ∧ w = φ (.inl (P.childIdx c)) := fun v hv w => by
    have := realize_R1_forbH1_iff (E_U := ∅) hsub (by rwa [hmk]) hv w
    rwa [Finset.empty_union] at this
  have hE_pos : ∀ e0 ∈ P.posH0,
      EStar H0 G (φ (.inl e0.1)) (match e0.2 with | .inl q => φ (.inl q) | .inr u => u) := fun e0 he0 => by
    have := realize_EStar_posH0 (E_U := ∅) hsub he0
    rwa [Finset.empty_union] at this
  have hE_forb : ∀ e0 ∈ P.forbH0,
      ¬EStar H0 G (φ (.inl e0.1)) (match e0.2 with | .inl q => φ (.inl q) | .inr u => u) := fun e0 he0 => by
    have := realize_not_EStar_forbH0 (E_U := ∅) (by rwa [hmk]) he0
    rwa [Finset.empty_union] at this
  -- Exact R1-neighborhood characterization for x, chain nodes, and y_t
  have hR1_x : ∀ w : Fin n, R1 H1 G (φ (.inl (towerXIdx a h))) w ↔
      ∃ t : Fin (h + 1), w = φ (.inl (towerChainNode a h t ⟨0, by dsimp only [towerL]; omega⟩)) := by
    intro w
    have hx_mem : towerXIdx a h ∈ P.forbH1 := by
      change towerXIdx a h ∈ Finset.univ.filter fun v : Fin (2 + towerNumChild a h) =>
        v.val = 0 ∨ (2 ≤ v.val ∧ v.val < 2 + (h + 1) * towerL a)
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inl rfl⟩
    rw [hR1_forb _ hx_mem w]
    constructor
    · rintro ⟨c, hpc, rfl⟩
      unfold towerParent at hpc
      split_ifs at hpc with hlt hmod
      · have hL : 0 < towerL a := by dsimp only [towerL]; omega
        let t : Fin (h + 1) := ⟨c.val / towerL a, (Nat.div_lt_iff_lt_mul hL).mpr hlt⟩
        refine ⟨t, congrArg φ (congrArg Sum.inl (Fin.ext ?_))⟩
        dsimp only [TreePattern.childIdx, P, towerPattern, towerChainNode, towerChainChild, t]
        have hdiv := Nat.div_add_mod c.val (towerL a)
        rw [hmod, add_zero, mul_comm] at hdiv; omega
      · have hv := congrArg Fin.val hpc; dsimp only [towerXIdx] at hv
        have hc1 : 1 ≤ c.val := by
          by_contra h0
          have hc_eq : c.val = 0 := by omega
          simp [hc_eq] at hmod
        omega
      · have hv := congrArg Fin.val hpc; dsimp only [towerYNode, towerChainNode, towerChainChild, towerXIdx] at hv; omega
    · rintro ⟨t, rfl⟩
      refine ⟨towerChainChild a h t ⟨0, by dsimp only [towerL]; omega⟩, ?_, rfl⟩
      rw [towerParent_chain]; simp
  have hR1_chain : ∀ (t : Fin (h + 1)) (j : Fin (towerL a)) (hj : j.val + 1 < towerL a) (w : Fin n),
      R1 H1 G (φ (.inl (towerChainNode a h t j))) w ↔
        w = φ (.inl (towerChainNode a h t ⟨j.val + 1, hj⟩)) := by
    intro t j hj w
    have hmem : towerChainNode a h t j ∈ P.forbH1 := by
      change towerChainNode a h t j ∈ Finset.univ.filter fun v : Fin (2 + towerNumChild a h) =>
        v.val = 0 ∨ (2 ≤ v.val ∧ v.val < 2 + (h + 1) * towerL a)
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, Or.inr ?_⟩
      dsimp only [towerChainNode, towerChainChild]
      have h1 : (t.val + 1) * towerL a ≤ (h + 1) * towerL a := Nat.mul_le_mul_right _ (by omega)
      have h2 : t.val * towerL a + j.val < (t.val + 1) * towerL a := by
        have hj' := j.isLt; rw [add_mul, one_mul]; omega
      omega
    rw [hR1_forb _ hmem w]
    constructor
    · rintro ⟨c, hpc, rfl⟩
      unfold towerParent at hpc
      split_ifs at hpc with hlt hmod
      · have hv := congrArg Fin.val hpc; dsimp only [towerXIdx, towerChainNode, towerChainChild] at hv; omega
      · have hv := congrArg Fin.val hpc; dsimp only [towerChainNode, towerChainChild] at hv
        exact congrArg φ (congrArg Sum.inl (Fin.ext (by dsimp only [TreePattern.childIdx, P, towerPattern, towerChainNode, towerChainChild]; omega)))
      · have hv := congrArg Fin.val hpc; dsimp only [towerYNode, towerChainNode, towerChainChild] at hv
        set t' := leafLevel (h + 1) (c.val - (h + 1) * towerL a) (by
          have hc := c.isLt; dsimp only [towerNumChild] at hc; omega)
        have hmod1 : (t.val * towerL a + j.val) % towerL a = j.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        have hmod2 : (t'.val * towerL a + (towerL a - 1)) % towerL a = towerL a - 1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [towerL]; omega)]
        have heq_in : t'.val * towerL a + (towerL a - 1) = t.val * towerL a + j.val := by omega
        have := congrArg (· % towerL a) heq_in
        rw [hmod1, hmod2] at this; omega
    · rintro rfl
      refine ⟨towerChainChild a h t ⟨j.val + 1, hj⟩, ?_, rfl⟩
      rw [towerParent_chain, dif_neg (by dsimp only; omega)]
      congr 1
  have hR1_y : ∀ (t : Fin (h + 1)) (w : Fin n),
      R1 H1 G (φ (.inl (towerYNode a h t))) w ↔
        ∃ k : Fin (tower t.val), w = φ (.inl (towerLeafNode a h t k)) := by
    intro t w
    have hmem : towerYNode a h t ∈ P.forbH1 := by
      change towerYNode a h t ∈ Finset.univ.filter fun v : Fin (2 + towerNumChild a h) =>
        v.val = 0 ∨ (2 ≤ v.val ∧ v.val < 2 + (h + 1) * towerL a)
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, Or.inr ?_⟩
      dsimp only [towerYNode, towerChainNode, towerChainChild]
      have h1 : (t.val + 1) * towerL a ≤ (h + 1) * towerL a := Nat.mul_le_mul_right _ (by omega)
      have hL : 1 ≤ towerL a := by dsimp only [towerL]; omega
      have h2 : t.val * towerL a + (towerL a - 1) < (t.val + 1) * towerL a := by
        rw [add_mul, one_mul]; omega
      omega
    rw [hR1_forb _ hmem w]
    constructor
    · rintro ⟨c, hpc, rfl⟩
      unfold towerParent at hpc
      split_ifs at hpc with hlt hmod
      · have hv := congrArg Fin.val hpc; dsimp only [towerXIdx, towerYNode, towerChainNode, towerChainChild] at hv; omega
      · have hv := congrArg Fin.val hpc; dsimp only [towerYNode, towerChainNode, towerChainChild] at hv
        have hc_eq : c.val = t.val * towerL a + towerL a := by
          have hL : 1 ≤ towerL a := by dsimp only [towerL]; omega
          omega
        have hmod0 : c.val % towerL a = 0 := by
          rw [hc_eq, show t.val * towerL a + towerL a = (t.val + 1) * towerL a by ring, Nat.mul_mod_left]
        exact (hmod hmod0).elim
      · set t' := leafLevel (h + 1) (c.val - (h + 1) * towerL a) _
        have hv := congrArg Fin.val hpc; dsimp only [towerYNode, towerChainNode, towerChainChild] at hv
        have ht_eq : t' = t := Fin.ext (by
          have hL : 0 < towerL a := by dsimp only [towerL]; omega
          have hmul : t'.val * towerL a = t.val * towerL a := by omega
          exact Nat.eq_of_mul_eq_mul_right hL hmul)
        have hb := leafLevel_bounds (h + 1) (c.val - (h + 1) * towerL a) (by
          have hc := c.isLt; dsimp only [towerNumChild] at hc; omega)
        change towerPrefix t'.val ≤ c.val - (h + 1) * towerL a ∧
          c.val - (h + 1) * towerL a < towerPrefix (t'.val + 1) at hb
        rw [ht_eq] at hb
        have htp : towerPrefix (t.val + 1) = towerPrefix t.val + tower t.val := rfl
        let k : Fin (tower t.val) := ⟨c.val - (h + 1) * towerL a - towerPrefix t.val, by omega⟩
        refine ⟨k, congrArg φ (congrArg Sum.inl (Fin.ext ?_))⟩
        dsimp only [TreePattern.childIdx, P, towerPattern, towerLeafNode, towerLeafChild, k]; omega
    · rintro ⟨k, rfl⟩
      exact ⟨towerLeafChild a h t k, towerParent_leaf a h t k, rfl⟩
  -- Exact R1Chain d from x characterization by induction on d
  have hChain_iff : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdL : d ≤ towerL a) (w : Fin n),
      R1Chain H1 d G (φ (.inl (towerXIdx a h))) w ↔
        ∃ t : Fin (h + 1), w = φ (.inl (towerChainNode a h t ⟨d - 1, by omega⟩)) := by
    intro d
    induction d with
    | zero => intro hd1; omega
    | succ d ih =>
      intro _ hdL w
      by_cases hd0 : d = 0
      · subst hd0
        simp only [R1Chain, exists_eq_right]
        exact hR1_x w
      · have hd1' : 1 ≤ d := by omega
        have hdL' : d ≤ towerL a := by omega
        have hstep_rev : ∀ (k : ℕ) (u v : Fin n),
            R1Chain H1 (k + 1) G u v ↔ ∃ z : Fin n, R1Chain H1 k G u z ∧ R1 H1 G z v := by
          intro k
          induction k with
          | zero => intro u v; simp [R1Chain]
          | succ k ihk =>
            intro u v
            simp only [R1Chain]
            constructor
            · rintro ⟨z1, hz1, hrest⟩
              rcases (ihk z1 v).mp hrest with ⟨z2, hch, hlast⟩
              exact ⟨z2, ⟨z1, hz1, hch⟩, hlast⟩
            · rintro ⟨z2, ⟨z1, hz1, hch⟩, hlast⟩
              exact ⟨z1, hz1, (ihk z1 v).mpr ⟨z2, hch, hlast⟩⟩
        rw [hstep_rev]
        have hdm1 : d - 1 + 1 < towerL a := by omega
        have hidx_eq : (⟨d - 1 + 1, hdm1⟩ : Fin (towerL a)) = ⟨d + 1 - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        constructor
        · rintro ⟨z, hzch, hzw⟩
          rcases (ih hd1' hdL' z).mp hzch with ⟨t, rfl⟩
          have hlast := (hR1_chain t ⟨d - 1, by omega⟩ hdm1 w).mp hzw
          refine ⟨t, hlast.trans ?_⟩
          rw [hidx_eq]
        · rintro ⟨t, rfl⟩
          refine ⟨φ (.inl (towerChainNode a h t ⟨d - 1, by omega⟩)),
            (ih hd1' hdL' _).mpr ⟨t, rfl⟩, ?_⟩
          have hlast := (hR1_chain t ⟨d - 1, by omega⟩ hdm1 _).mpr rfl
          rwa [hidx_eq] at hlast
  have hChainL : ∀ w : Fin n, R1Chain H1 (towerL a) G (φ (.inl (towerXIdx a h))) w ↔
      ∃ t : Fin (h + 1), w = φ (.inl (towerYNode a h t)) :=
    hChain_iff (towerL a) (by dsimp only [towerL]; omega) le_rfl
  -- Exact cardinality |B1(y_t)| = tower t
  have hB1_card : ∀ t : Fin (h + 1), (B1 H1 G (φ (.inl (towerYNode a h t)))).card = tower t.val := by
    intro t
    have hbij : (B1 H1 G (φ (.inl (towerYNode a h t)))).card = (Finset.univ : Finset (Fin (tower t.val))).card := by
      refine Finset.card_bij (fun w _ => Classical.choose ((hR1_y t w).mp ((mem_B1 H1 G _ w).mp ‹_›))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w1 hw1 w2 hw2 hcho
        have h1 := Classical.choose_spec ((hR1_y t w1).mp ((mem_B1 H1 G _ w1).mp hw1))
        have h2 := Classical.choose_spec ((hR1_y t w2).mp ((mem_B1 H1 G _ w2).mp hw2))
        rw [h1, h2, hcho]
      · intro k _
        refine ⟨φ (.inl (towerLeafNode a h t k)), (mem_B1 H1 G _ _).mpr ((hR1_y t _).mpr ⟨k, rfl⟩), ?_⟩
        have hspec := Classical.choose_spec ((hR1_y t (φ (.inl (towerLeafNode a h t k)))).mp ((hR1_y t _).mpr ⟨k, rfl⟩))
        have hinj := towerLeafNode_inj (Sum.inl.inj (φ.injective hspec))
        exact Fin.ext hinj.2.symm
    simpa only [Finset.card_univ, Fintype.card_fin] using hbij
  -- Exact EStar(w_even, y_t) ↔ Even t
  have hE_parity : ∀ t : Fin (h + 1),
      EStar H0 G (φ (.inl (towerWIdx a h))) (φ (.inl (towerYNode a h t))) ↔ Even t.val := by
    intro t
    by_cases hev : Even t.val
    · refine ⟨fun _ => hev, fun _ => ?_⟩
      have hpos : (towerWIdx a h, Sum.inl (towerYNode a h t)) ∈ P.posH0 := by
        change (towerWIdx a h, Sum.inl (towerYNode a h t)) ∈ towerPosH0 a h n
        simp only [towerPosH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨t, hev, rfl⟩
      exact hE_pos _ hpos
    · refine ⟨fun hE => ?_, fun h => (hev h).elim⟩
      have hforb : (towerWIdx a h, Sum.inl (towerYNode a h t)) ∈ P.forbH0 := by
        change (towerWIdx a h, Sum.inl (towerYNode a h t)) ∈ towerForbH0 a h n
        simp only [towerForbH0, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨t, hev, rfl⟩
      exact (hE_forb _ hforb hE).elim
  -- Consecutive power step IsPowerStep y_t y_{t+1}
  have hStep : ∀ t : Fin h,
      IsPowerStep H1 H0 G (φ (.inl (towerYNode a h ⟨t.val, by omega⟩)))
        (φ (.inl (towerYNode a h ⟨t.val + 1, by omega⟩))) := by
    intro t
    have hE_leaf : ∀ (k : Fin (tower (t.val + 1))) (u : Fin (tower t.val)),
        EStar H0 G (φ (.inl (towerLeafNode a h ⟨t.val + 1, by omega⟩ k)))
          (φ (.inl (towerLeafNode a h ⟨t.val, by omega⟩ u))) ↔ u ∈ eqPowFin (tower t.val) k := by
      intro k u
      by_cases hu : u ∈ eqPowFin (tower t.val) k
      · refine ⟨fun _ => hu, fun _ => ?_⟩
        have hpos : (towerLeafNode a h ⟨t.val + 1, by omega⟩ k,
            Sum.inl (towerLeafNode a h ⟨t.val, by omega⟩ u)) ∈ P.posH0 := by
          change (towerLeafNode a h ⟨t.val + 1, by omega⟩ k,
            Sum.inl (towerLeafNode a h ⟨t.val, by omega⟩ u)) ∈ towerPosH0 a h n
          simp only [towerPosH0, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          exact Or.inr ⟨t, k, u, hu, rfl⟩
        exact hE_pos _ hpos
      · refine ⟨fun hE => ?_, fun h => (hu h).elim⟩
        have hforb : (towerLeafNode a h ⟨t.val + 1, by omega⟩ k,
            Sum.inl (towerLeafNode a h ⟨t.val, by omega⟩ u)) ∈ P.forbH0 := by
          change (towerLeafNode a h ⟨t.val + 1, by omega⟩ k,
            Sum.inl (towerLeafNode a h ⟨t.val, by omega⟩ u)) ∈ towerForbH0 a h n
          simp only [towerForbH0, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          exact Or.inr ⟨t, k, u, Finset.mem_compl.mpr hu, rfl⟩
        exact (hE_forb _ hforb hE).elim
    refine ⟨?_, ?_, ?_⟩
    · intro z1 z2 hz1 hz2 hne
      rcases (hR1_y ⟨t.val + 1, by omega⟩ z1).mp hz1 with ⟨k1, rfl⟩
      rcases (hR1_y ⟨t.val + 1, by omega⟩ z2).mp hz2 with ⟨k2, rfl⟩
      have hkne : k1 ≠ k2 := fun h => hne (by rw [h])
      have hSne : eqPowFin (tower t.val) k1 ≠ eqPowFin (tower t.val) k2 :=
        fun h => hkne ((eqPowFin (tower t.val)).injective h)
      have hex : ∃ u : Fin (tower t.val), ¬(u ∈ eqPowFin (tower t.val) k1 ↔ u ∈ eqPowFin (tower t.val) k2) := by
        by_contra hall; push Not at hall; exact hSne (Finset.ext hall)
      rcases hex with ⟨u, hdiff⟩
      refine ⟨φ (.inl (towerLeafNode a h ⟨t.val, by omega⟩ u)), (hR1_y ⟨t.val, by omega⟩ _).mpr ⟨u, rfl⟩, ?_⟩
      rw [hE_leaf k1 u, hE_leaf k2 u]; exact hdiff
    · let k0 : Fin (tower (t.val + 1)) := (eqPowFin (tower t.val)).symm ∅
      refine ⟨φ (.inl (towerLeafNode a h ⟨t.val + 1, by omega⟩ k0)),
        (hR1_y ⟨t.val + 1, by omega⟩ _).mpr ⟨k0, rfl⟩, fun v hv => ?_⟩
      rcases (hR1_y ⟨t.val, by omega⟩ v).mp hv with ⟨u, rfl⟩
      rw [hE_leaf k0 u, Equiv.apply_symm_apply]; simp
    · intro z v0 hz hv0
      rcases (hR1_y ⟨t.val + 1, by omega⟩ z).mp hz with ⟨k, rfl⟩
      rcases (hR1_y ⟨t.val, by omega⟩ v0).mp hv0 with ⟨u0, rfl⟩
      let k' : Fin (tower (t.val + 1)) := (eqPowFin (tower t.val)).symm (insert u0 (eqPowFin (tower t.val) k))
      refine ⟨φ (.inl (towerLeafNode a h ⟨t.val + 1, by omega⟩ k')),
        (hR1_y ⟨t.val + 1, by omega⟩ _).mpr ⟨k', rfl⟩, ?_, ?_⟩
      · rw [hE_leaf k' u0, Equiv.apply_symm_apply]; exact Finset.mem_insert_self u0 _
      · intro v hv hvne
        rcases (hR1_y ⟨t.val, by omega⟩ v).mp hv with ⟨u, rfl⟩
        have hune : u ≠ u0 := fun h => hvne (by rw [h])
        rw [hE_leaf k' u, hE_leaf k u, Equiv.apply_symm_apply, Finset.mem_insert]
        exact ⟨fun h => h.resolve_left hune, Or.inr⟩
  -- Assemble ValidTower witness!
  let x := φ (.inl (towerXIdx a h))
  let w_even := φ (.inl (towerWIdx a h))
  let y_start := φ (.inl (towerYNode a h ⟨0, by omega⟩))
  let y_end := φ (.inl (towerYNode a h ⟨h, by omega⟩))
  refine ⟨x, w_even, y_start, y_end, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hE_parity ⟨h, by omega⟩⟩
  · exact (hChainL y_start).mpr ⟨⟨0, by omega⟩, rfl⟩
  · exact (hChainL y_end).mpr ⟨⟨h, by omega⟩, rfl⟩
  · refine ⟨φ (.inl (towerLeafNode a h ⟨0, by omega⟩ ⟨0, by simp [tower]⟩)),
      (hR1_y ⟨0, by omega⟩ _).mpr ⟨⟨0, by simp [tower]⟩, rfl⟩, fun u' hu' => ?_⟩
    rcases (hR1_y ⟨0, by omega⟩ u').mp hu' with ⟨k, rfl⟩
    have hk0 : k = ⟨0, by simp [tower]⟩ := Fin.ext (by have := k.isLt; simp [tower] at this; omega)
    rw [hk0]
  · rintro ⟨y', hps⟩
    have hcard := card_B1_of_isPowerStep H1 H0 G y_end y' hps
    rw [hB1_card ⟨h, by omega⟩] at hcard
    have hle : (B1 H1 G y').card ≤ C1 * (Nat.log 2 n + 10) := hB1_max y'
    have htw_eq : 2 ^ tower h = tower (h + 1) := rfl
    rw [htw_eq] at hcard
    omega
  · exact (hE_parity ⟨0, by omega⟩).mpr Even.zero
  · intro y hy hne
    rcases (hChainL y).mp hy with ⟨t, rfl⟩
    have ht_lt : t.val < h := by
      have ht_le := t.isLt
      by_contra hge
      have hth : t = ⟨h, by omega⟩ := Fin.ext (by dsimp only; omega)
      exact hne (by rw [hth])
    refine ⟨φ (.inl (towerYNode a h ⟨t.val + 1, by omega⟩)),
      (hChainL _).mpr ⟨⟨t.val + 1, by omega⟩, rfl⟩, ?_⟩
    have := hStep ⟨t.val, ht_lt⟩
    simpa only [Fin.eta] using this
  · intro y y' hy hy' hps
    rcases (hChainL y).mp hy with ⟨t, rfl⟩
    rcases (hChainL y').mp hy' with ⟨t', rfl⟩
    have hcard := card_B1_of_isPowerStep H1 H0 G _ _ hps
    rw [hB1_card t, hB1_card t'] at hcard
    have ht'_eq : t'.val = t.val + 1 := tower_strictMono.injective hcard
    rw [hE_parity t, hE_parity t', ht'_eq]
    exact Nat.even_add_one

/-- Event E3: under E1, a ValidTower of height h with exact end-parity exists with
failure probability ≤ 1 / 12 for all sufficiently large h. -/
private lemma prob_towerExists (hH3 : H3) (hH4 : H4) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (hIso : GraphIso H1 H0) (C1 : ℕ) :
    ∃ H3 : ℕ, 3 ≤ H3 ∧ ∀ h : ℕ, H3 ≤ h →
      let n := nSeq h
      let L := towerL a
      let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
      bernoulliProb (offDiagPairs n) p
        (fun S => (∀ y : Fin n, (B1 H1 (mkGraph S) y).card ≤ C1 * (Nat.log 2 n + 10)) ∧
          ¬∃ x w_even y_start y_end : Fin n,
            ValidTower H1 H0 L (mkGraph S) x w_even y_start y_end ∧
            (EStar H0 (mkGraph S) w_even y_end ↔ Even h)) ≤ 1 / 12 := by
  classical
  obtain ⟨N0, hN0⟩ := prob_realizePattern_fail_le hH3 hH4 ha hab H1 H0 hIso
  obtain ⟨Hc, hHc⟩ := tower_gt_poly C1
  let Csz : ℕ := 2 * (towerL a + H1.v + H0.v + 10) * (towerL a + H1.v + 5)
  refine ⟨max 4 (max N0 (max Hc (2 * Csz + 10))), by omega, fun h hh => ?_⟩
  intro n L p
  have hh3 : 3 ≤ h := by omega
  have hn_ge_N0 : N0 ≤ n := le_trans (le_trans (by omega : N0 ≤ h) (by have := tower_ge_succ h; omega : h ≤ tower h)) (nSeq_ge_tower h)
  have hn_one : 1 ≤ n := le_trans (tower_pos h) (nSeq_ge_tower h)
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn_one
  have hC1_lt : C1 * (Nat.log 2 n + 10) < tower (h + 1) := by
    rw [natLog2_nSeq]; exact hHc h (by omega)
  let P := towerPattern a h n
  -- Size bounds on P_tower: O((tower h)^2) ≤ (1/2) * (tower h)^3 ≤ (log n)^(1/4)
  have htw_ge : 2 * Csz + 10 ≤ tower h := le_trans (by omega) (tower_ge_succ h)
  have htw_pos : 1 ≤ tower h := tower_pos h
  have hh1_le_tw : h + 1 ≤ tower h := tower_ge_succ h
  have htw_le_sq : tower h ≤ (tower h) ^ 2 := by nlinarith only [htw_pos]
  have hnumChild_le : towerNumChild a h ≤ (towerL a + 1) * (tower h) ^ 2 := by
    dsimp only [towerNumChild]
    have h1 : (h + 1) * towerL a ≤ (tower h) ^ 2 * towerL a :=
      Nat.mul_le_mul_right _ (hh1_le_tw.trans htw_le_sq)
    have h2 : towerPrefix (h + 1) ≤ (tower h) ^ 2 := by
      calc towerPrefix (h + 1) ≤ (h + 1) * tower h := towerPrefix_le h
        _ ≤ tower h * tower h := Nat.mul_le_mul_right _ hh1_le_tw
        _ = (tower h) ^ 2 := (sq _).symm
    have h3 : (tower h) ^ 2 * towerL a + (tower h) ^ 2 = (towerL a + 1) * (tower h) ^ 2 := by ring
    omega
  have hsum_leaf_pairs : ∑ t : Fin h, tower (t.val + 1) * tower t.val ≤ (tower h) ^ 2 := by
    calc ∑ t : Fin h, tower (t.val + 1) * tower t.val
        ≤ ∑ _t : Fin h, tower h * tower (h - 1) := Finset.sum_le_sum fun t _ =>
          Nat.mul_le_mul (tower_strictMono.monotone (by omega)) (tower_strictMono.monotone (by omega))
      _ = h * (tower h * tower (h - 1)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = tower h * (h * tower (h - 1)) := by ring
      _ ≤ tower h * tower h := Nat.mul_le_mul_left _ (h_mul_tower_prev_le hh3)
      _ = (tower h) ^ 2 := (sq _).symm
  have hpos_le : P.posH0.card ≤ 2 * (tower h) ^ 2 := by
    dsimp only [P, towerPattern, towerPosH0]
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 : ((Finset.univ.filter (fun t : Fin (h + 1) => Even t.val)).image
        (fun t => (towerWIdx a h, (Sum.inl (towerYNode a h t) : Fin (2 + towerNumChild a h) ⊕ Fin n)))).card ≤ (tower h) ^ 2 := by
      refine le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) ?_)
      rw [Finset.card_univ, Fintype.card_fin]
      exact hh1_le_tw.trans htw_le_sq
    have h2 : ((Finset.univ : Finset (Fin h)).biUnion fun t : Fin h =>
        (Finset.univ : Finset (Fin (tower (t.val + 1)))).biUnion fun k =>
          (eqPowFin (tower t.val) k).image fun u =>
            (towerLeafNode a h ⟨t.val + 1, by omega⟩ k,
              (Sum.inl (towerLeafNode a h ⟨t.val, by omega⟩ u) : Fin (2 + towerNumChild a h) ⊕ Fin n))).card ≤ (tower h) ^ 2 := by
      refine le_trans Finset.card_biUnion_le ?_
      refine le_trans (Finset.sum_le_sum fun t _ => ?_) hsum_leaf_pairs
      refine le_trans Finset.card_biUnion_le ?_
      calc ∑ k : Fin (tower (t.val + 1)), ((eqPowFin (tower t.val) k).image fun u =>
            (towerLeafNode a h ⟨t.val + 1, by omega⟩ k,
              (Sum.inl (towerLeafNode a h ⟨t.val, by omega⟩ u) : Fin (2 + towerNumChild a h) ⊕ Fin n))).card
          ≤ ∑ _k : Fin (tower (t.val + 1)), tower t.val := Finset.sum_le_sum fun k _ => by
            refine le_trans Finset.card_image_le ?_
            have := Finset.card_le_univ (eqPowFin (tower t.val) k)
            simpa only [Fintype.card_fin] using this
        _ = tower (t.val + 1) * tower t.val := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hforb0_le : P.forbH0.card ≤ 2 * (tower h) ^ 2 := by
    dsimp only [P, towerPattern, towerForbH0]
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 : ((Finset.univ.filter (fun t : Fin (h + 1) => ¬Even t.val)).image
        (fun t => (towerWIdx a h, (Sum.inl (towerYNode a h t) : Fin (2 + towerNumChild a h) ⊕ Fin n)))).card ≤ (tower h) ^ 2 := by
      refine le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) ?_)
      rw [Finset.card_univ, Fintype.card_fin]
      exact hh1_le_tw.trans htw_le_sq
    have h2 : ((Finset.univ : Finset (Fin h)).biUnion fun t : Fin h =>
        (Finset.univ : Finset (Fin (tower (t.val + 1)))).biUnion fun k =>
          ((eqPowFin (tower t.val) k)ᶜ : Finset (Fin (tower t.val))).image fun u =>
            (towerLeafNode a h ⟨t.val + 1, by omega⟩ k,
              (Sum.inl (towerLeafNode a h ⟨t.val, by omega⟩ u) : Fin (2 + towerNumChild a h) ⊕ Fin n))).card ≤ (tower h) ^ 2 := by
      refine le_trans Finset.card_biUnion_le ?_
      refine le_trans (Finset.sum_le_sum fun t _ => ?_) hsum_leaf_pairs
      refine le_trans Finset.card_biUnion_le ?_
      calc ∑ k : Fin (tower (t.val + 1)), (((eqPowFin (tower t.val) k)ᶜ : Finset (Fin (tower t.val))).image fun u =>
            (towerLeafNode a h ⟨t.val + 1, by omega⟩ k,
              (Sum.inl (towerLeafNode a h ⟨t.val, by omega⟩ u) : Fin (2 + towerNumChild a h) ⊕ Fin n))).card
          ≤ ∑ _k : Fin (tower (t.val + 1)), tower t.val := Finset.sum_le_sum fun k _ => by
            refine le_trans Finset.card_image_le ?_
            have := Finset.card_le_univ ((eqPowFin (tower t.val) k)ᶜ : Finset (Fin (tower t.val)))
            simpa only [Fintype.card_fin] using this
        _ = tower (t.val + 1) * tower t.val := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hforb1_le : P.forbH1.card ≤ (towerL a + 2) * (tower h) ^ 2 := by
    dsimp only [P, towerPattern]
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : 2 + (towerL a + 1) * (tower h) ^ 2 ≤ (towerL a + 2) * (tower h) ^ 2 := by
      have hsq2 : 2 ≤ (tower h) ^ 2 := by nlinarith only [htw_ge]
      nlinarith only [hsq2]
    omega
  have hCsz_dom : (Csz : ℝ) * (tower h : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    have h1 : (2 * Csz : ℝ) ≤ (tower h : ℝ) := by exact_mod_cast (by omega : 2 * Csz ≤ tower h)
    have hsq_nn : (0 : ℝ) ≤ (tower h : ℝ) ^ 2 := sq_nonneg _
    have h2 : (Csz : ℝ) * (tower h : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (tower h : ℝ) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right h1 hsq_nn
      have : (tower h : ℝ) * (tower h : ℝ) ^ 2 = (tower h : ℝ) ^ 3 := by ring
      linarith only [hm, this]
    exact h2.trans (q_nSeq_ge h)
  have hvP_le : (Fintype.card (OmegaV H1 H0 P) : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    have hnat : Fintype.card (OmegaV H1 H0 P) ≤ Csz * (tower h) ^ 2 := by
      rw [card_OmegaV_eq]
      change (2 + towerNumChild a h) + towerNumChild a h * (H1.v - 1) + P.posH0.card * H0.v ≤ Csz * (tower h) ^ 2
      have h1 : towerNumChild a h * (H1.v - 1) ≤ (towerL a + 1) * (tower h) ^ 2 * H1.v :=
        Nat.mul_le_mul hnumChild_le (Nat.sub_le H1.v 1)
      have h2 : P.posH0.card * H0.v ≤ 2 * (tower h) ^ 2 * H0.v := Nat.mul_le_mul_right H0.v hpos_le
      have hsq2 : 2 ≤ (tower h) ^ 2 := by nlinarith only [htw_ge]
      have hC : 1 + (towerL a + 1) + (towerL a + 1) * H1.v + 2 * H0.v ≤ Csz := by
        dsimp only [Csz]
        nlinarith only [Nat.zero_le (towerL a), Nat.zero_le H1.v, Nat.zero_le H0.v]
      calc (2 + towerNumChild a h) + towerNumChild a h * (H1.v - 1) + P.posH0.card * H0.v
          ≤ ((tower h) ^ 2 + (towerL a + 1) * (tower h) ^ 2) + (towerL a + 1) * (tower h) ^ 2 * H1.v +
              2 * (tower h) ^ 2 * H0.v := by omega
        _ = (1 + (towerL a + 1) + (towerL a + 1) * H1.v + 2 * H0.v) * (tower h) ^ 2 := by ring
        _ ≤ Csz * (tower h) ^ 2 := Nat.mul_le_mul_right _ hC
    exact (by exact_mod_cast hnat : (Fintype.card (OmegaV H1 H0 P) : ℝ) ≤ (Csz : ℝ) * (tower h : ℝ) ^ 2).trans hCsz_dom
  have hU_le : (P.U.card : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    have h0 : (P.U.card : ℝ) = 0 := by simp [P, towerPattern]
    rw [h0]
    exact le_trans (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 3)) (q_nSeq_ge h)
  have hmu_le : ((P.forbH1.card + 2 * P.forbH0.card : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    have hnat : P.forbH1.card + 2 * P.forbH0.card ≤ Csz * (tower h) ^ 2 := by
      have hC : towerL a + 6 ≤ Csz := by
        dsimp only [Csz]
        nlinarith only [Nat.zero_le (towerL a), Nat.zero_le H1.v, Nat.zero_le H0.v]
      calc P.forbH1.card + 2 * P.forbH0.card
          ≤ (towerL a + 2) * (tower h) ^ 2 + 2 * (2 * (tower h) ^ 2) := Nat.add_le_add hforb1_le (Nat.mul_le_mul_left 2 hforb0_le)
        _ = (towerL a + 6) * (tower h) ^ 2 := by ring
        _ ≤ Csz * (tower h) ^ 2 := Nat.mul_le_mul_right _ hC
    exact (by exact_mod_cast hnat : ((P.forbH1.card + 2 * P.forbH0.card : ℕ) : ℝ) ≤ (Csz : ℝ) * (tower h : ℝ) ^ 2).trans hCsz_dom
  have hmono : bernoulliProb (offDiagPairs n) p
      (fun S => (∀ y : Fin n, (B1 H1 (mkGraph S) y).card ≤ C1 * (Nat.log 2 n + 10)) ∧
        ¬∃ x w_even y_start y_end : Fin n,
          ValidTower H1 H0 L (mkGraph S) x w_even y_start y_end ∧
          (EStar H0 (mkGraph S) w_even y_end ↔ Even h)) ≤
      bernoulliProb (freeEdges n P.U) p (fun S => ¬RealizePattern H1 H0 P ∅ S) := by
    have hfe : freeEdges n P.U = offDiagPairs n := freeEdges_empty n
    rw [hfe]
    exact bernoulliProb_mono (offDiagPairs n) hp0 hp1 fun S _ ⟨hB1, hno⟩ hreal =>
      hno (towerPattern_realize H1 H0 S hB1 hC1_lt hreal)
  have hexp_le : Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) ≤ 1 / 12 := by
    have htw2 : (2 : ℝ) ≤ (tower h : ℝ) := by exact_mod_cast (by omega : 2 ≤ tower h)
    have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h12 : (2 : ℝ) ^ 12 ≤ (tower h : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) htw2 12
      linarith only [log_nSeq_ge h, h12]
    have h54 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4) := Real.one_le_rpow hlog1 (by norm_num)
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h4 : (16 : ℝ) ≤ Real.exp 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hinv : Real.exp (-4) ≤ 1 / 16 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h4
    have hle4 : Real.exp (-8 * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 4)) ≤ Real.exp (-4) :=
      Real.exp_le_exp.mpr (by linarith only [h54])
    linarith only [hle4, hinv]
  exact hmono.trans ((hN0 n hn_ge_N0 P ∅ (fun _ h => absurd h (Finset.notMem_empty _)) hvP_le hU_le hmu_le).trans hexp_le)
/-- Existentially quantify k bound variables down to a Formula. -/
private def exs0 {α : Type*} : ∀ (k : ℕ),
    Language.graph.BoundedFormula α k → Language.graph.Formula α
  | 0, φ => φ
  | k + 1, φ => exs0 k φ.ex

private lemma realize_exs0 {α M : Type*} [Language.graph.Structure M] :
    ∀ (k : ℕ) (φ : Language.graph.BoundedFormula α k) (v : α → M),
    (exs0 k φ).Realize v ↔ ∃ ys : Fin k → M, φ.Realize v ys
  | 0, φ, v => by
    unfold exs0
    rw [Language.Formula.Realize]
    exact ⟨fun h => ⟨default, h⟩, fun ⟨ys, h⟩ => by rwa [Subsingleton.elim ys default] at h⟩
  | k + 1, φ, v => by
    unfold exs0
    rw [realize_exs0 k φ.ex v]
    simp only [Language.BoundedFormula.realize_ex]
    constructor
    · rintro ⟨ys, y, h⟩
      exact ⟨Fin.snoc ys y, h⟩
    · rintro ⟨ys, h⟩
      exact ⟨Fin.init ys, ys (Fin.last k), by rwa [Fin.snoc_init_self]⟩

/-- Substitute a 1-ary Formula into a BoundedFormula with m bound variables. -/
private def apply1 {α : Type*} {m : ℕ} (φ : Language.graph.Formula (Fin 1))
    (t0 : α ⊕ Fin m) : Language.graph.BoundedFormula α m :=
  Language.BoundedFormula.relabel (fun _ => t0) φ

private lemma realize_apply1 {α M : Type*} [Language.graph.Structure M] {m : ℕ}
    (φ : Language.graph.Formula (Fin 1)) (t0 : α ⊕ Fin m)
    (v : α → M) (xs : Fin m → M) :
    (apply1 φ t0).Realize v xs ↔ φ.Realize ![Sum.elim v xs t0] := by
  unfold apply1
  rw [Language.BoundedFormula.realize_relabel, Language.Formula.Realize]
  have h1 : Sum.elim v (xs ∘ Fin.castAdd 0) ∘ (fun _ : Fin 1 => t0) = ![Sum.elim v xs t0] := by
    funext i; fin_cases i; cases t0 <;> simp
  have h2 : xs ∘ (Fin.natAdd m : Fin 0 → Fin (m + 0)) = default := Subsingleton.elim _ _
  rw [h1, h2]

/-- Substitute a 2-ary Formula into a BoundedFormula with m bound variables. -/
private def apply2 {α : Type*} {m : ℕ} (φ : Language.graph.Formula (Fin 2))
    (t0 t1 : α ⊕ Fin m) : Language.graph.BoundedFormula α m :=
  Language.BoundedFormula.relabel (fun i => if i = 0 then t0 else t1) φ

private lemma realize_apply2 {α M : Type*} [Language.graph.Structure M] {m : ℕ}
    (φ : Language.graph.Formula (Fin 2)) (t0 t1 : α ⊕ Fin m)
    (v : α → M) (xs : Fin m → M) :
    (apply2 φ t0 t1).Realize v xs ↔ φ.Realize ![Sum.elim v xs t0, Sum.elim v xs t1] := by
  unfold apply2
  rw [Language.BoundedFormula.realize_relabel, Language.Formula.Realize]
  have h1 : Sum.elim v (xs ∘ Fin.castAdd 0) ∘ (fun i : Fin 2 => if i = 0 then t0 else t1) =
      ![Sum.elim v xs t0, Sum.elim v xs t1] := by
    funext i; fin_cases i <;> (cases t0 <;> cases t1 <;> simp)
  have h2 : xs ∘ (Fin.natAdd m : Fin 0 → Fin (m + 0)) = default := Subsingleton.elim _ _
  rw [h1, h2]

private lemma graph_relMap_adj {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) :
    @Language.Structure.RelMap Language.graph (Fin n) G.structure 2 Language.adj ![a, b] ↔ G.Adj a b :=
  Iff.rfl

/-- First-order formula expressing R1(y, v) (free vars 0 = y, 1 = v). -/
private def formR1 {a b : ℕ} (H1 : GraphH1 a b) : Language.graph.Formula (Fin 2) :=
  let termOf : Fin 1 ⊕ Fin H1.v → Language.graph.Term (Fin 2 ⊕ Fin H1.v) := fun x =>
    match x with
    | .inl _ => Language.Term.var (.inl 0)
    | .inr u => Language.Term.var (.inr u)
  let nodes : List (Fin 1 ⊕ Fin H1.v) := [Sum.inl 0] ++ (List.finRange H1.v).map Sum.inr
  let pairs : List ((Fin 1 ⊕ Fin H1.v) × (Fin 1 ⊕ Fin H1.v)) :=
    nodes.flatMap fun x1 => nodes.map fun x2 => (x1, x2)
  let distForms : List (Language.graph.BoundedFormula (Fin 2) H1.v) :=
    (pairs.filter fun p => decide (p.1 ≠ p.2)).map fun p =>
      ((termOf p.1).bdEqual (termOf p.2)).not
  let adjForms : List (Language.graph.BoundedFormula (Fin 2) H1.v) :=
    (pairs.filter fun p => decide (H1.rooted.graph.Adj p.1 p.2)).map fun p =>
      Language.adj.boundedFormula₂ (termOf p.1) (termOf p.2)
  let specForm : Language.graph.BoundedFormula (Fin 2) H1.v :=
    (Language.Term.var (.inr H1.special)).bdEqual (Language.Term.var (.inl 1))
  exs0 H1.v (specForm ⊓ distForms.foldr (· ⊓ ·) ⊤ ⊓ adjForms.foldr (· ⊓ ·) ⊤)

private lemma formR1_realize_iff {a b n : ℕ} (H1 : GraphH1 a b)
    (G : SimpleGraph (Fin n)) (y v : Fin n) :
    @Language.Formula.Realize Language.graph (Fin n) G.structure (Fin 2) (formR1 H1) ![y, v] ↔
      R1 H1 G y v := by
  letI : Language.graph.Structure (Fin n) := G.structure
  unfold formR1
  rw [realize_exs0]
  simp only [Language.BoundedFormula.realize_inf]
  have hnodes : ∀ x : Fin 1 ⊕ Fin H1.v,
      x ∈ ([Sum.inl 0] ++ (List.finRange H1.v).map Sum.inr : List (Fin 1 ⊕ Fin H1.v)) := by
    intro x; cases x with
    | inl i => rw [Subsingleton.elim i 0]; simp
    | inr u => simp [List.mem_finRange]
  have hmem_pairs : ∀ x1 x2 : Fin 1 ⊕ Fin H1.v,
      (x1, x2) ∈ (([Sum.inl (0 : Fin 1)] ++ (List.finRange H1.v).map Sum.inr : List (Fin 1 ⊕ Fin H1.v)).flatMap fun a1 =>
        ([Sum.inl (0 : Fin 1)] ++ (List.finRange H1.v).map Sum.inr : List (Fin 1 ⊕ Fin H1.v)).map fun a2 => (a1, a2)) :=
    fun x1 x2 => List.mem_flatMap.mpr ⟨x1, hnodes x1, List.mem_map.mpr ⟨x2, hnodes x2, rfl⟩⟩
  constructor
  · rintro ⟨ys, ⟨hspec, hdist⟩, hadj⟩
    simp only [Language.BoundedFormula.realize_bdEqual, Language.Term.realize,
      Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_one, Matrix.head_cons] at hspec
    simp only [Language.BoundedFormula.realize_foldr_inf, List.mem_map, List.mem_filter,
      decide_eq_true_eq, forall_exists_index, and_imp] at hdist hadj
    let toF : Fin 1 ⊕ Fin H1.v → Fin n := fun x => match x with | .inl _ => y | .inr u => ys u
    have hinj : Function.Injective toF := by
      intro x1 x2 heq
      by_contra hne
      have hnot := hdist _ (x1, x2) (hmem_pairs x1 x2) hne rfl
      simp only [Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_bdEqual] at hnot
      apply hnot
      cases x1 <;> cases x2 <;> simpa [toF] using heq
    refine ⟨⟨toF, hinj⟩, ?_, rfl, hspec⟩
    intro x1 x2 hA
    have hrel := hadj _ (x1, x2) (hmem_pairs x1 x2) hA rfl
    simp only [Language.BoundedFormula.realize_rel₂, graph_relMap_adj] at hrel
    cases x1 <;> cases x2 <;> simpa [toF] using hrel
  · rintro ⟨f, hfc, hf0, hfs⟩
    refine ⟨fun u => f (.inr u), ⟨?_, ?_⟩, ?_⟩
    · simp only [Language.BoundedFormula.realize_bdEqual, Language.Term.realize,
        Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_one, Matrix.head_cons]
      exact hfs
    · simp only [Language.BoundedFormula.realize_foldr_inf, List.mem_map, List.mem_filter,
        decide_eq_true_eq, forall_exists_index, and_imp]
      rintro _ ⟨x1, x2⟩ _ hne rfl
      simp only [Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_bdEqual]
      intro heq
      apply hne
      apply f.injective
      cases x1 with
      | inl i =>
        rw [Subsingleton.elim i 0]
        cases x2 with
        | inl j => rw [Subsingleton.elim j 0]
        | inr u => simpa [hf0] using heq
      | inr u1 =>
        cases x2 with
        | inl j => rw [Subsingleton.elim j 0]; simpa [hf0] using heq
        | inr u2 => simpa using heq
    · simp only [Language.BoundedFormula.realize_foldr_inf, List.mem_map, List.mem_filter,
        decide_eq_true_eq, forall_exists_index, and_imp]
      rintro _ ⟨x1, x2⟩ _ hA rfl
      simp only [Language.BoundedFormula.realize_rel₂, graph_relMap_adj]
      have hG := hfc x1 x2 hA
      cases x1 with
      | inl i =>
        rw [Subsingleton.elim i 0] at hG
        cases x2 with
        | inl j => rw [Subsingleton.elim j 0] at hG; exact (G.loopless.irrefl _ hG).elim
        | inr u => simpa [hf0] using hG
      | inr u1 =>
        cases x2 with
        | inl j => rw [Subsingleton.elim j 0] at hG; simpa [hf0] using hG
        | inr u2 => simpa using hG

/-- First-order formula expressing a directed H0-copy between free vars 0 = u and 1 = v. -/
private def formCopyH0Dir {a b v1 : ℕ} (H0 : GraphH0 a b v1) : Language.graph.Formula (Fin 2) :=
  let termOf : Fin 2 ⊕ Fin H0.v → Language.graph.Term (Fin 2 ⊕ Fin H0.v) := fun x =>
    match x with
    | .inl i => Language.Term.var (.inl i)
    | .inr u => Language.Term.var (.inr u)
  let nodes : List (Fin 2 ⊕ Fin H0.v) := [Sum.inl 0, Sum.inl 1] ++ (List.finRange H0.v).map Sum.inr
  let pairs : List ((Fin 2 ⊕ Fin H0.v) × (Fin 2 ⊕ Fin H0.v)) :=
    nodes.flatMap fun x1 => nodes.map fun x2 => (x1, x2)
  let distForms : List (Language.graph.BoundedFormula (Fin 2) H0.v) :=
    (pairs.filter fun p => decide (p.1 ≠ p.2)).map fun p =>
      ((termOf p.1).bdEqual (termOf p.2)).not
  let adjForms : List (Language.graph.BoundedFormula (Fin 2) H0.v) :=
    (pairs.filter fun p => decide (H0.rooted.graph.Adj p.1 p.2)).map fun p =>
      Language.adj.boundedFormula₂ (termOf p.1) (termOf p.2)
  exs0 H0.v (distForms.foldr (· ⊓ ·) ⊤ ⊓ adjForms.foldr (· ⊓ ·) ⊤)

private lemma formCopyH0Dir_realize_iff {a b v1 n : ℕ} (H0 : GraphH0 a b v1)
    (G : SimpleGraph (Fin n)) (u v : Fin n) :
    @Language.Formula.Realize Language.graph (Fin n) G.structure (Fin 2) (formCopyH0Dir H0) ![u, v] ↔
      ∃ f : Fin 2 ⊕ Fin H0.v ↪ Fin n, IsCopyH0 H0 G f ∧ f (.inl 0) = u ∧ f (.inl 1) = v := by
  letI : Language.graph.Structure (Fin n) := G.structure
  unfold formCopyH0Dir
  rw [realize_exs0]
  simp only [Language.BoundedFormula.realize_inf]
  have hnodes : ∀ x : Fin 2 ⊕ Fin H0.v,
      x ∈ ([Sum.inl 0, Sum.inl 1] ++ (List.finRange H0.v).map Sum.inr : List (Fin 2 ⊕ Fin H0.v)) := by
    intro x; cases x with
    | inl i => fin_cases i <;> simp
    | inr w => simp [List.mem_finRange]
  have hmem_pairs : ∀ x1 x2 : Fin 2 ⊕ Fin H0.v,
      (x1, x2) ∈ (([Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)] ++ (List.finRange H0.v).map Sum.inr : List (Fin 2 ⊕ Fin H0.v)).flatMap fun a1 =>
        ([Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)] ++ (List.finRange H0.v).map Sum.inr : List (Fin 2 ⊕ Fin H0.v)).map fun a2 => (a1, a2)) :=
    fun x1 x2 => List.mem_flatMap.mpr ⟨x1, hnodes x1, List.mem_map.mpr ⟨x2, hnodes x2, rfl⟩⟩
  constructor
  · rintro ⟨ys, hdist, hadj⟩
    simp only [Language.BoundedFormula.realize_foldr_inf, List.mem_map, List.mem_filter,
      decide_eq_true_eq, forall_exists_index, and_imp] at hdist hadj
    let toF : Fin 2 ⊕ Fin H0.v → Fin n := Sum.elim ![u, v] ys
    have hinj : Function.Injective toF := by
      intro x1 x2 heq
      by_contra hne
      have hnot := hdist _ (x1, x2) (hmem_pairs x1 x2) hne rfl
      simp only [Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_bdEqual] at hnot
      apply hnot
      cases x1 <;> cases x2 <;> simpa [toF] using heq
    refine ⟨⟨toF, hinj⟩, ?_, rfl, rfl⟩
    intro x1 x2 hA
    have hrel := hadj _ (x1, x2) (hmem_pairs x1 x2) hA rfl
    simp only [Language.BoundedFormula.realize_rel₂, graph_relMap_adj] at hrel
    cases x1 <;> cases x2 <;> simpa [toF] using hrel
  · rintro ⟨f, hfc, hf0, hf1⟩
    have hf_inl : ∀ i : Fin 2, f (.inl i) = ![u, v] i := by
      intro i; fin_cases i <;> simp [hf0, hf1]
    refine ⟨fun w => f (.inr w), ?_, ?_⟩
    · simp only [Language.BoundedFormula.realize_foldr_inf, List.mem_map, List.mem_filter,
        decide_eq_true_eq, forall_exists_index, and_imp]
      rintro _ ⟨x1, x2⟩ _ hne rfl
      simp only [Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_bdEqual]
      intro heq
      apply hne
      apply f.injective
      cases x1 <;> cases x2 <;> simpa [hf_inl] using heq
    · simp only [Language.BoundedFormula.realize_foldr_inf, List.mem_map, List.mem_filter,
        decide_eq_true_eq, forall_exists_index, and_imp]
      rintro _ ⟨x1, x2⟩ _ hA rfl
      simp only [Language.BoundedFormula.realize_rel₂, graph_relMap_adj]
      have hG := hfc x1 x2 hA
      cases x1 <;> cases x2 <;> simpa [hf_inl] using hG

/-- First-order formula expressing symmetric EStar(u, v). -/
private def formEStar {a b v1 : ℕ} (H0 : GraphH0 a b v1) : Language.graph.Formula (Fin 2) :=
  formCopyH0Dir H0 ⊔ (formCopyH0Dir H0).relabel (fun i => if i = 0 then 1 else 0)

private lemma formEStar_realize_iff {a b v1 n : ℕ} (H0 : GraphH0 a b v1)
    (G : SimpleGraph (Fin n)) (u v : Fin n) :
    @Language.Formula.Realize Language.graph (Fin n) G.structure (Fin 2) (formEStar H0) ![u, v] ↔
      EStar H0 G u v := by
  letI : Language.graph.Structure (Fin n) := G.structure
  unfold formEStar EStar
  rw [Language.Formula.realize_sup, Language.Formula.realize_relabel, formCopyH0Dir_realize_iff]
  have hswap : (![u, v] ∘ fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) = ![v, u] := by
    funext i; fin_cases i <;> simp
  rw [hswap, formCopyH0Dir_realize_iff]

/-- First-order formula expressing R1Chain L x y. -/
private def formR1Chain {a b : ℕ} (H1 : GraphH1 a b) : ℕ → Language.graph.Formula (Fin 2)
  | 0 => (Language.Term.var (.inl 0) : Language.graph.Term (Fin 2 ⊕ Fin 0)).bdEqual (Language.Term.var (.inl 1))
  | L + 1 => (apply2 (formR1 H1) (.inl 0) (.inr 0) ⊓ apply2 (formR1Chain H1 L) (.inr 0) (.inl 1)).ex

private lemma formR1Chain_realize_iff {a b n : ℕ} (H1 : GraphH1 a b) (G : SimpleGraph (Fin n)) :
    ∀ (L : ℕ) (x y : Fin n),
    @Language.Formula.Realize Language.graph (Fin n) G.structure (Fin 2) (formR1Chain H1 L) ![x, y] ↔
      R1Chain H1 L G x y
  | 0, x, y => by
    letI : Language.graph.Structure (Fin n) := G.structure
    simp [formR1Chain, R1Chain, Language.Formula.Realize]
  | L + 1, x, y => by
    letI : Language.graph.Structure (Fin n) := G.structure
    unfold formR1Chain R1Chain
    rw [Language.Formula.Realize, Language.BoundedFormula.realize_ex]
    refine exists_congr fun z => ?_
    rw [Language.BoundedFormula.realize_inf, realize_apply2, realize_apply2]
    have hs0 : (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) 0 = z := by simp [Fin.snoc]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hs0]
    rw [formR1_realize_iff, formR1Chain_realize_iff H1 G L z y]

/-- First-order formula expressing IsSingleton y (free var 0 = y). -/
private def formIsSingleton {a b : ℕ} (H1 : GraphH1 a b) : Language.graph.Formula (Fin 1) :=
  (apply2 (formR1 H1) (.inl 0) (.inr 0) ⊓
    ((apply2 (formR1 H1) (.inl 0) (.inr 1)).imp
      ((Language.Term.var (.inr 1)).bdEqual (Language.Term.var (.inr 0)))).all).ex

private lemma formIsSingleton_realize_iff {a b n : ℕ} (H1 : GraphH1 a b)
    (G : SimpleGraph (Fin n)) (y : Fin n) :
    @Language.Formula.Realize Language.graph (Fin n) G.structure (Fin 1) (formIsSingleton H1) ![y] ↔
      IsSingleton H1 G y := by
  letI : Language.graph.Structure (Fin n) := G.structure
  unfold formIsSingleton IsSingleton
  rw [Language.Formula.Realize, Language.BoundedFormula.realize_ex]
  refine exists_congr fun u => ?_
  rw [Language.BoundedFormula.realize_inf, realize_apply2, Language.BoundedFormula.realize_all]
  have hs0 : (Fin.snoc (default : Fin 0 → Fin n) u : Fin 1 → Fin n) 0 = u := by simp [Fin.snoc]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, hs0, formR1_realize_iff]
  refine and_congr Iff.rfl (forall_congr' fun u' => ?_)
  rw [Language.BoundedFormula.realize_imp, realize_apply2, Language.BoundedFormula.realize_bdEqual]
  have h0 : (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) u : Fin 1 → Fin n) u' : Fin 2 → Fin n) 0 = u := by simp [Fin.snoc]
  have h1 : (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) u : Fin 1 → Fin n) u' : Fin 2 → Fin n) 1 = u' := by simp [Fin.snoc]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Language.Term.realize, h0, h1, formR1_realize_iff]

/-- First-order formula expressing IsPowerStep y y' (free vars 0 = y, 1 = y'). -/
private def formIsPowerStep {a b : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) :
    Language.graph.Formula (Fin 2) :=
  let extForm : Language.graph.Formula (Fin 2) :=
    (((apply2 (formR1 H1) (.inl 1) (.inr 0) ⊓ apply2 (formR1 H1) (.inl 1) (.inr 1) ⊓
        ((Language.Term.var (.inr 0)).bdEqual (Language.Term.var (.inr 1))).not).imp
      ((apply2 (formR1 H1) (.inl 0) (.inr 2) ⊓
        ((apply2 (formEStar H0) (.inr 0) (.inr 2)).iff
          (apply2 (formEStar H0) (.inr 1) (.inr 2))).not).ex)).all).all
  let emptyForm : Language.graph.Formula (Fin 2) :=
    (apply2 (formR1 H1) (.inl 1) (.inr 0) ⊓
      ((apply2 (formR1 H1) (.inl 0) (.inr 1)).imp
        (apply2 (formEStar H0) (.inr 0) (.inr 1)).not).all).ex
  let addForm : Language.graph.Formula (Fin 2) :=
    (((apply2 (formR1 H1) (.inl 1) (.inr 0) ⊓ apply2 (formR1 H1) (.inl 0) (.inr 1)).imp
      ((apply2 (formR1 H1) (.inl 1) (.inr 2) ⊓ apply2 (formEStar H0) (.inr 2) (.inr 1) ⊓
        (((apply2 (formR1 H1) (.inl 0) (.inr 3) ⊓
            ((Language.Term.var (.inr 3)).bdEqual (Language.Term.var (.inr 1))).not).imp
          ((apply2 (formEStar H0) (.inr 2) (.inr 3)).iff
            (apply2 (formEStar H0) (.inr 0) (.inr 3)))).all)).ex)).all).all
  extForm ⊓ emptyForm ⊓ addForm

private lemma formIsPowerStep_realize_iff {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (G : SimpleGraph (Fin n)) (y y' : Fin n) :
    @Language.Formula.Realize Language.graph (Fin n) G.structure (Fin 2)
      (formIsPowerStep H1 H0) ![y, y'] ↔ IsPowerStep H1 H0 G y y' := by
  letI : Language.graph.Structure (Fin n) := G.structure
  unfold formIsPowerStep IsPowerStep
  rw [Language.Formula.realize_inf, Language.Formula.realize_inf]
  let extForm : Language.graph.Formula (Fin 2) :=
    (((apply2 (formR1 H1) (.inl 1) (.inr 0) ⊓ apply2 (formR1 H1) (.inl 1) (.inr 1) ⊓
        ((Language.Term.var (.inr 0)).bdEqual (Language.Term.var (.inr 1))).not).imp
      ((apply2 (formR1 H1) (.inl 0) (.inr 2) ⊓
        ((apply2 (formEStar H0) (.inr 0) (.inr 2)).iff
          (apply2 (formEStar H0) (.inr 1) (.inr 2))).not).ex)).all).all
  let emptyForm : Language.graph.Formula (Fin 2) :=
    (apply2 (formR1 H1) (.inl 1) (.inr 0) ⊓
      ((apply2 (formR1 H1) (.inl 0) (.inr 1)).imp
        (apply2 (formEStar H0) (.inr 0) (.inr 1)).not).all).ex
  let addForm : Language.graph.Formula (Fin 2) :=
    (((apply2 (formR1 H1) (.inl 1) (.inr 0) ⊓ apply2 (formR1 H1) (.inl 0) (.inr 1)).imp
      ((apply2 (formR1 H1) (.inl 1) (.inr 2) ⊓ apply2 (formEStar H0) (.inr 2) (.inr 1) ⊓
        (((apply2 (formR1 H1) (.inl 0) (.inr 3) ⊓
            ((Language.Term.var (.inr 3)).bdEqual (Language.Term.var (.inr 1))).not).imp
          ((apply2 (formEStar H0) (.inr 2) (.inr 3)).iff
            (apply2 (formEStar H0) (.inr 0) (.inr 3)))).all)).ex)).all).all
  have h1 : extForm.Realize ![y, y'] ↔
      (∀ z1 z2 : Fin n, R1 H1 G y' z1 → R1 H1 G y' z2 → z1 ≠ z2 →
        ∃ u : Fin n, R1 H1 G y u ∧ ¬(EStar H0 G z1 u ↔ EStar H0 G z2 u)) := by
    rw [Language.Formula.Realize]
    dsimp only [extForm]
    simp only [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_imp,
      Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_not,
      Language.BoundedFormula.realize_bdEqual, Language.BoundedFormula.realize_ex,
      Language.BoundedFormula.realize_iff, realize_apply2, Language.Term.realize,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      formR1_realize_iff, formEStar_realize_iff, and_imp]
    refine forall_congr' fun z1 => forall_congr' fun z2 => ?_
    have ha0 : (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z1 : Fin 1 → Fin n) z2 : Fin 2 → Fin n) 0 = z1 := by simp [Fin.snoc]
    have ha1 : (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z1 : Fin 1 → Fin n) z2 : Fin 2 → Fin n) 1 = z2 := by simp [Fin.snoc]
    have hb0 : ∀ u, (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z1 : Fin 1 → Fin n) z2 : Fin 2 → Fin n) u : Fin 3 → Fin n) 0 = z1 := fun u => by simp [Fin.snoc]
    have hb1 : ∀ u, (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z1 : Fin 1 → Fin n) z2 : Fin 2 → Fin n) u : Fin 3 → Fin n) 1 = z2 := fun u => by simp [Fin.snoc]
    have hb2 : ∀ u, (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z1 : Fin 1 → Fin n) z2 : Fin 2 → Fin n) u : Fin 3 → Fin n) 2 = u := fun u => by simp [Fin.snoc]
    simp only [ha0, ha1, hb0, hb1, hb2]
  have h2 : emptyForm.Realize ![y, y'] ↔
      (∃ z : Fin n, R1 H1 G y' z ∧ ∀ u : Fin n, R1 H1 G y u → ¬EStar H0 G z u) := by
    rw [Language.Formula.Realize]
    dsimp only [emptyForm]
    simp only [Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_inf,
      Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_imp,
      Language.BoundedFormula.realize_not, realize_apply2,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      formR1_realize_iff, formEStar_realize_iff]
    refine exists_congr fun z => ?_
    have ha0 : (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) 0 = z := by simp [Fin.snoc]
    have hb0 : ∀ u, (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) u : Fin 2 → Fin n) 0 = z := fun u => by simp [Fin.snoc]
    have hb1 : ∀ u, (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) u : Fin 2 → Fin n) 1 = u := fun u => by simp [Fin.snoc]
    simp only [ha0, hb0, hb1]
  have h3 : addForm.Realize ![y, y'] ↔
      (∀ z u0 : Fin n, R1 H1 G y' z → R1 H1 G y u0 →
        ∃ z' : Fin n, R1 H1 G y' z' ∧ EStar H0 G z' u0 ∧
          ∀ u : Fin n, R1 H1 G y u → u ≠ u0 → (EStar H0 G z' u ↔ EStar H0 G z u)) := by
    rw [Language.Formula.Realize]
    dsimp only [addForm]
    simp only [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_imp,
      Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_not,
      Language.BoundedFormula.realize_bdEqual, Language.BoundedFormula.realize_ex,
      Language.BoundedFormula.realize_iff, realize_apply2, Language.Term.realize,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      formR1_realize_iff, formEStar_realize_iff, and_imp]
    refine forall_congr' fun z => forall_congr' fun u0 => ?_
    have ha0 : (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) u0 : Fin 2 → Fin n) 0 = z := by simp [Fin.snoc]
    have ha1 : (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) u0 : Fin 2 → Fin n) 1 = u0 := by simp [Fin.snoc]
    have hb1 : ∀ z', (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) u0 : Fin 2 → Fin n) z' : Fin 3 → Fin n) 1 = u0 := fun z' => by simp [Fin.snoc]
    have hb2 : ∀ z', (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) u0 : Fin 2 → Fin n) z' : Fin 3 → Fin n) 2 = z' := fun z' => by simp [Fin.snoc]
    have hc0 : ∀ z' u, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) u0 : Fin 2 → Fin n) z' : Fin 3 → Fin n) u : Fin 4 → Fin n) 0 = z := fun z' u => by simp [Fin.snoc]
    have hc1 : ∀ z' u, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) u0 : Fin 2 → Fin n) z' : Fin 3 → Fin n) u : Fin 4 → Fin n) 1 = u0 := fun z' u => by simp [Fin.snoc]
    have hc2 : ∀ z' u, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) u0 : Fin 2 → Fin n) z' : Fin 3 → Fin n) u : Fin 4 → Fin n) 2 = z' := fun z' u => by simp [Fin.snoc]
    have hc3 : ∀ z' u, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → Fin n) z : Fin 1 → Fin n) u0 : Fin 2 → Fin n) z' : Fin 3 → Fin n) u : Fin 4 → Fin n) 3 = u := fun z' u => by simp [Fin.snoc]
    simp only [ha0, ha1, hb1, hb2, hc0, hc1, hc2, hc3, and_assoc]
  change (extForm.Realize ![y, y'] ∧ emptyForm.Realize ![y, y']) ∧ addForm.Realize ![y, y'] ↔ _
  rw [h1, h2, h3, and_assoc]

/-- First-order formula expressing NoNextLevel y (free var 0 = y). -/
private def formNoNextLevel {a b : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) :
    Language.graph.Formula (Fin 1) :=
  ((apply2 (formIsPowerStep H1 H0) (.inl 0) (.inr 0)).ex).not

private lemma formNoNextLevel_realize_iff {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (G : SimpleGraph (Fin n)) (y : Fin n) :
    @Language.Formula.Realize Language.graph (Fin n) G.structure (Fin 1)
      (formNoNextLevel H1 H0) ![y] ↔ NoNextLevel H1 H0 G y := by
  letI : Language.graph.Structure (Fin n) := G.structure
  unfold formNoNextLevel NoNextLevel
  rw [Language.Formula.Realize, Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_ex]
  refine not_congr (exists_congr fun y' => ?_)
  rw [realize_apply2]
  have hs0 : (Fin.snoc (default : Fin 0 → Fin n) y' : Fin 1 → Fin n) 0 = y' := by simp [Fin.snoc]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, hs0, formIsPowerStep_realize_iff]

/-- The Shelah-Spencer oscillating sentence phi:
∃ x w_even y_start y_end, ValidTower H1 H0 L G x w_even y_start y_end ∧ EStar H0 G w_even y_end. -/
private def sentencePhi {a b : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (L : ℕ) :
    Language.graph.Sentence :=
  -- Bound vars: 0 = x, 1 = w_even, 2 = y_start, 3 = y_end
  let c1 : Language.graph.BoundedFormula Empty 4 := apply2 (formR1Chain H1 L) (.inr 0) (.inr 2)
  let c2 : Language.graph.BoundedFormula Empty 4 := apply2 (formR1Chain H1 L) (.inr 0) (.inr 3)
  let c3 : Language.graph.BoundedFormula Empty 4 := apply1 (formIsSingleton H1) (.inr 2)
  let c4 : Language.graph.BoundedFormula Empty 4 := apply1 (formNoNextLevel H1 H0) (.inr 3)
  let c5 : Language.graph.BoundedFormula Empty 4 := apply2 (formEStar H0) (.inr 1) (.inr 2)
  let c6 : Language.graph.BoundedFormula Empty 4 :=
    ((apply2 (formR1Chain H1 L) (.inr 0) (.inr 4) ⊓
      ((Language.Term.var (.inr 4)).bdEqual (Language.Term.var (.inr 3))).not).imp
      ((apply2 (formR1Chain H1 L) (.inr 0) (.inr 5) ⊓
        apply2 (formIsPowerStep H1 H0) (.inr 4) (.inr 5)).ex)).all
  let c7 : Language.graph.BoundedFormula Empty 4 :=
    (((apply2 (formR1Chain H1 L) (.inr 0) (.inr 4) ⊓
      apply2 (formR1Chain H1 L) (.inr 0) (.inr 5) ⊓
      apply2 (formIsPowerStep H1 H0) (.inr 4) (.inr 5)).imp
      ((apply2 (formEStar H0) (.inr 1) (.inr 5)).iff
        (apply2 (formEStar H0) (.inr 1) (.inr 4)).not)).all).all
  let c8 : Language.graph.BoundedFormula Empty 4 := apply2 (formEStar H0) (.inr 1) (.inr 3)
  exs0 4 (c1 ⊓ c2 ⊓ c3 ⊓ c4 ⊓ c5 ⊓ c6 ⊓ c7 ⊓ c8)

private lemma sentencePhi_realize_iff {a b n : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (L : ℕ) (G : SimpleGraph (Fin n)) :
    @Language.Sentence.Realize Language.graph (Fin n) G.structure (sentencePhi H1 H0 L) ↔
      ∃ x w_even y_start y_end : Fin n,
        ValidTower H1 H0 L G x w_even y_start y_end ∧ EStar H0 G w_even y_end := by
  letI : Language.graph.Structure (Fin n) := G.structure
  rw [Language.Sentence.Realize]
  unfold sentencePhi
  rw [realize_exs0]
  have hbody : ∀ ys : Fin 4 → Fin n,
      (apply2 (formR1Chain H1 L) (.inr 0) (.inr 2) ⊓
        apply2 (formR1Chain H1 L) (.inr 0) (.inr 3) ⊓
        apply1 (formIsSingleton H1) (.inr 2) ⊓
        apply1 (formNoNextLevel H1 H0) (.inr 3) ⊓
        apply2 (formEStar H0) (.inr 1) (.inr 2) ⊓
        ((apply2 (formR1Chain H1 L) (.inr 0) (.inr 4) ⊓
          ((Language.Term.var (.inr 4)).bdEqual (Language.Term.var (.inr 3))).not).imp
          ((apply2 (formR1Chain H1 L) (.inr 0) (.inr 5) ⊓
            apply2 (formIsPowerStep H1 H0) (.inr 4) (.inr 5)).ex)).all ⊓
        (((apply2 (formR1Chain H1 L) (.inr 0) (.inr 4) ⊓
          apply2 (formR1Chain H1 L) (.inr 0) (.inr 5) ⊓
          apply2 (formIsPowerStep H1 H0) (.inr 4) (.inr 5)).imp
          ((apply2 (formEStar H0) (.inr 1) (.inr 5)).iff
            (apply2 (formEStar H0) (.inr 1) (.inr 4)).not)).all).all ⊓
        apply2 (formEStar H0) (.inr 1) (.inr 3) : Language.graph.BoundedFormula Empty 4).Realize default ys ↔
      (ValidTower H1 H0 L G (ys 0) (ys 1) (ys 2) (ys 3) ∧ EStar H0 G (ys 1) (ys 3)) := by
    intro ys
    unfold ValidTower
    simp only [Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_all,
      Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_not,
      Language.BoundedFormula.realize_bdEqual, Language.BoundedFormula.realize_ex,
      Language.BoundedFormula.realize_iff, realize_apply1, realize_apply2, Language.Term.realize,
      Sum.elim_inr, formR1Chain_realize_iff, formIsSingleton_realize_iff,
      formNoNextLevel_realize_iff, formEStar_realize_iff, formIsPowerStep_realize_iff, and_imp]
    have ha0 : ∀ y, (Fin.snoc ys y : Fin 5 → Fin n) 0 = ys 0 := fun y =>
      Fin.snoc_castSucc (α := fun _ => Fin n) y ys 0
    have ha3 : ∀ y, (Fin.snoc ys y : Fin 5 → Fin n) 3 = ys 3 := fun y =>
      Fin.snoc_castSucc (α := fun _ => Fin n) y ys 3
    have ha4 : ∀ y, (Fin.snoc ys y : Fin 5 → Fin n) 4 = y := fun y =>
      Fin.snoc_last (α := fun _ => Fin n) y ys
    have hb0 : ∀ y y', (Fin.snoc (Fin.snoc ys y : Fin 5 → Fin n) y' : Fin 6 → Fin n) 0 = ys 0 := fun y y' =>
      (Fin.snoc_castSucc (α := fun _ => Fin n) y' (Fin.snoc ys y : Fin 5 → Fin n) 0).trans (ha0 y)
    have hb1 : ∀ y y', (Fin.snoc (Fin.snoc ys y : Fin 5 → Fin n) y' : Fin 6 → Fin n) 1 = ys 1 := fun y y' =>
      (Fin.snoc_castSucc (α := fun _ => Fin n) y' (Fin.snoc ys y : Fin 5 → Fin n) 1).trans
        (Fin.snoc_castSucc (α := fun _ => Fin n) y ys 1)
    have hb4 : ∀ y y', (Fin.snoc (Fin.snoc ys y : Fin 5 → Fin n) y' : Fin 6 → Fin n) 4 = y := fun y y' =>
      (Fin.snoc_castSucc (α := fun _ => Fin n) y' (Fin.snoc ys y : Fin 5 → Fin n) 4).trans (ha4 y)
    have hb5 : ∀ y y', (Fin.snoc (Fin.snoc ys y : Fin 5 → Fin n) y' : Fin 6 → Fin n) 5 = y' := fun y y' =>
      Fin.snoc_last (α := fun _ => Fin n) y' (Fin.snoc ys y : Fin 5 → Fin n)
    simp only [ha0, ha3, ha4, hb0, hb1, hb4, hb5]
    tauto
  simp_rw [hbody]
  constructor
  · rintro ⟨ys, h⟩
    exact ⟨ys 0, ys 1, ys 2, ys 3, h⟩
  · rintro ⟨x, w, y0, y1, h⟩
    refine ⟨![x, w, y0, y1], ?_⟩
    simpa using h
/-- On E1 ∩ E2, every ValidTower of G has exact height h, forcing EStar(w_even, y_end) ↔ Even h. -/
private lemma height_of_validTower {a b n h L : ℕ} (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v)
    (hh : 1 ≤ h) (G : SimpleGraph (Fin n))
    (hE1 : ∀ y : Fin n, (B1 H1 G y).card < tower (h + 1))
    (hE2 : ∀ U : Finset (Fin n), U.card ≤ tower (h - 1) → ∃ y' : Fin n, IsPowerStepOn H1 H0 G U y')
    {x w_even y_start y_end : Fin n}
    (hvt : ValidTower H1 H0 L G x w_even y_start y_end) :
    EStar H0 G w_even y_end ↔ Even h := by
  rcases hvt with ⟨hch_s, _, hsing, hno_end, hE_s, hstep_all, hparity⟩
  have hlevel : ∀ k : ℕ, k ≤ h →
      ∃ y : Fin n, R1Chain H1 L G x y ∧ (B1 H1 G y).card = tower k ∧ (EStar H0 G w_even y ↔ Even k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨y_start, hch_s, ?_, ⟨fun _ => Even.zero, fun _ => hE_s⟩⟩
      rcases hsing with ⟨u, huR, hu_uniq⟩
      have hset : B1 H1 G y_start = {u} := by
        ext v; simp only [mem_B1, Finset.mem_singleton]
        exact ⟨hu_uniq v, fun h => h ▸ huR⟩
      rw [hset, Finset.card_singleton]; rfl
    | succ k ih =>
      intro hk_le
      rcases ih (by omega) with ⟨yk, hchk, hcardk, hpark⟩
      have hyk_ne : yk ≠ y_end := by
        intro heq
        subst heq
        have hle_prev : (B1 H1 G yk).card ≤ tower (h - 1) := by
          rw [hcardk]; exact tower_strictMono.monotone (by omega)
        rcases hE2 (B1 H1 G yk) hle_prev with ⟨y', hy'⟩
        exact hno_end ⟨y', (isPowerStep_iff_on H1 H0 G yk y').mpr hy'⟩
      rcases hstep_all yk hchk hyk_ne with ⟨yk1, hchk1, hps⟩
      refine ⟨yk1, hchk1, ?_, ?_⟩
      · rw [card_B1_of_isPowerStep H1 H0 G yk yk1 hps, hcardk]; rfl
      · rw [hparity yk yk1 hchk hchk1 hps, hpark]
        exact Nat.even_add_one.symm
  rcases hlevel h le_rfl with ⟨yh, hchh, hcardh, hparh⟩
  have hyh_eq : yh = y_end := by
    by_contra hne
    rcases hstep_all yh hchh hne with ⟨y', _, hps⟩
    have hcard' := card_B1_of_isPowerStep H1 H0 G yh y' hps
    rw [hcardh] at hcard'
    have hlt := hE1 y'
    have htw : 2 ^ tower h = tower (h + 1) := rfl
    omega
  rwa [← hyh_eq]

/-- Parity dichotomy: along n_h = 2^((tower h)^12), P(G(n_h, n_h^{-a/b}) ⊨ phi) is
≥ 3/4 for large even h and ≤ 1/4 for large odd h. -/
private lemma parity_dichotomy (hH3 : H3) (hH4 : H4) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (H1 : GraphH1 a b) (H0 : GraphH0 a b H1.v) (hIso : GraphIso H1 H0)
    (C1 N1 : ℕ)
    (hE1 : ∀ n : ℕ, N1 ≤ n → bernoulliProb (offDiagPairs n) ((n : ℝ) ^ (-(a : ℝ) / (b : ℝ)))
      (fun S => ∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 H1 (mkGraph S) y).card) ≤ 1 / 12) :
    ∃ H0_all : ℕ, ∀ h : ℕ, H0_all ≤ h →
      let n := nSeq h
      let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
      let φ := sentencePhi H1 H0 (towerL a)
      (Even h → (3 / 4 : ℝ) ≤ bernoulliProb (offDiagPairs n) p
        (fun S => @Language.Sentence.Realize Language.graph (Fin n) (mkGraph S).structure φ)) ∧
      (¬Even h → bernoulliProb (offDiagPairs n) p
        (fun S => @Language.Sentence.Realize Language.graph (Fin n) (mkGraph S).structure φ) ≤ 1 / 4) := by
  obtain ⟨K2, _, hE2⟩ := prob_universalNextLevel hH3 hH4 ha hab H1 H0 hIso
  obtain ⟨K3, _, hE3⟩ := prob_towerExists hH3 hH4 ha hab H1 H0 hIso C1
  obtain ⟨Hc, hHc⟩ := tower_gt_poly C1
  refine ⟨max N1 (max K2 (max K3 (max Hc 4))), fun h hh => ?_⟩
  intro n p φ
  have hn_ge_N1 : N1 ≤ n := le_trans (le_trans (by omega : N1 ≤ h) (by have := tower_ge_succ h; omega : h ≤ tower h)) (nSeq_ge_tower h)
  have hn_one : 1 ≤ n := le_trans (tower_pos h) (nSeq_ge_tower h)
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha (by omega) hn_one
  have hC1_lt : C1 * (Nat.log 2 n + 10) < tower (h + 1) := by
    rw [natLog2_nSeq]; exact hHc h (by omega)
  have hb1 : bernoulliProb (offDiagPairs n) p
      (fun S => ∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 H1 (mkGraph S) y).card) ≤ 1 / 12 :=
    hE1 n hn_ge_N1
  have hb2 : bernoulliProb (offDiagPairs n) p
      (fun S => ∃ U : Finset (Fin n), U.card ≤ tower (h - 1) ∧
        ¬∃ y' : Fin n, IsPowerStepOn H1 H0 (mkGraph S) U y') ≤ 1 / 12 :=
    hE2 h (by omega)
  have hb3 : bernoulliProb (offDiagPairs n) p
      (fun S => (∀ y : Fin n, (B1 H1 (mkGraph S) y).card ≤ C1 * (Nat.log 2 n + 10)) ∧
        ¬∃ x w_even y_start y_end : Fin n,
          ValidTower H1 H0 (towerL a) (mkGraph S) x w_even y_start y_end ∧
          (EStar H0 (mkGraph S) w_even y_end ↔ Even h)) ≤ 1 / 12 :=
    hE3 h (by omega)
  constructor
  · intro hev
    have hfail : bernoulliProb (offDiagPairs n) p
        (fun S => ¬@Language.Sentence.Realize Language.graph (Fin n) (mkGraph S).structure φ) ≤ 1 / 4 := by
      have hsub : bernoulliProb (offDiagPairs n) p
          (fun S => ¬@Language.Sentence.Realize Language.graph (Fin n) (mkGraph S).structure φ) ≤
          bernoulliProb (offDiagPairs n) p
            (fun S => (∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 H1 (mkGraph S) y).card) ∨
              ((∀ y : Fin n, (B1 H1 (mkGraph S) y).card ≤ C1 * (Nat.log 2 n + 10)) ∧
                ¬∃ x w_even y_start y_end : Fin n,
                  ValidTower H1 H0 (towerL a) (mkGraph S) x w_even y_start y_end ∧
                  (EStar H0 (mkGraph S) w_even y_end ↔ Even h))) := by
        refine bernoulliProb_mono (offDiagPairs n) hp0 hp1 fun S _ hnot => ?_
        by_cases h1 : ∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 H1 (mkGraph S) y).card
        · exact Or.inl h1
        · right
          push Not at h1
          refine ⟨h1, ?_⟩
          rintro ⟨x, w, y0, y1, hvt, hpar⟩
          exact hnot ((sentencePhi_realize_iff H1 H0 (towerL a) (mkGraph S)).mpr ⟨x, w, y0, y1, hvt, hpar.mpr hev⟩)
      have hor := bernoulliProb_or_le (offDiagPairs n) hp0 hp1
        (fun S => ∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 H1 (mkGraph S) y).card)
        (fun S => (∀ y : Fin n, (B1 H1 (mkGraph S) y).card ≤ C1 * (Nat.log 2 n + 10)) ∧
          ¬∃ x w_even y_start y_end : Fin n,
            ValidTower H1 H0 (towerL a) (mkGraph S) x w_even y_start y_end ∧
            (EStar H0 (mkGraph S) w_even y_end ↔ Even h))
      linarith only [hsub, hor, hb1, hb3]
    have hcompl := bernoulliProb_compl (offDiagPairs n) p
      (fun S => @Language.Sentence.Realize Language.graph (Fin n) (mkGraph S).structure φ)
    linarith only [hfail, hcompl]
  · intro hodd
    have hsub : bernoulliProb (offDiagPairs n) p
        (fun S => @Language.Sentence.Realize Language.graph (Fin n) (mkGraph S).structure φ) ≤
        bernoulliProb (offDiagPairs n) p
          (fun S => (∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 H1 (mkGraph S) y).card) ∨
            (∃ U : Finset (Fin n), U.card ≤ tower (h - 1) ∧
              ¬∃ y' : Fin n, IsPowerStepOn H1 H0 (mkGraph S) U y')) := by
      refine bernoulliProb_mono (offDiagPairs n) hp0 hp1 fun S _ hsat => ?_
      by_cases h1 : ∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 H1 (mkGraph S) y).card
      · exact Or.inl h1
      · right
        by_contra h2
        push Not at h1 h2
        rcases (sentencePhi_realize_iff H1 H0 (towerL a) (mkGraph S)).mp hsat with ⟨x, w, y0, y1, hvt, hE⟩
        have hE1' : ∀ y : Fin n, (B1 H1 (mkGraph S) y).card < tower (h + 1) := fun y =>
          lt_of_le_of_lt (h1 y) hC1_lt
        have hpar := height_of_validTower H1 H0 (by omega) (mkGraph S) hE1' h2 hvt
        exact hodd (hpar.mp hE)
    have hor := bernoulliProb_or_le (offDiagPairs n) hp0 hp1
      (fun S => ∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 H1 (mkGraph S) y).card)
      (fun S => ∃ U : Finset (Fin n), U.card ≤ tower (h - 1) ∧
        ¬∃ y' : Fin n, IsPowerStepOn H1 H0 (mkGraph S) U y')
    linarith only [hsub, hor, hb1, hb2]

theorem main : H1 → H2 → H3 → H4 → type_of% @ShelahSpencerZeroOneLaw.zeroOne_rational := by
  intro hH1 hH2 hH3 hH4 α hα hrat
  classical
  obtain ⟨a, b, ha, hab, hratio⟩ := exists_nat_ratio_of_not_irrational hα hrat
  obtain ⟨v1, G1, sp, v0, G0, r1, r2, hbal1, hbal0, hadj1, hr1, hr2, hiso_raw⟩ := hH1 a b (by omega) hab
  let rg1 : RootedGraph 1 v1 := ⟨G1, Classical.decRel G1.Adj, hbal1.2.1⟩
  let rg0 : RootedGraph 2 v0 := ⟨G0, Classical.decRel G0.Adj, hbal0.2.1⟩
  have hsub1 : ∀ T : Finset (Fin v1), rg1.subEdgeCount T =
      (G1.edgeFinset.filter fun e => ∀ x ∈ e, x.elim (fun _ => True) (· ∈ T)).card := fun T => by
    dsimp only [RootedGraph.subEdgeCount, rg1]
    refine congrArg Finset.card (Finset.ext fun e => ?_)
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨he, hall⟩; refine ⟨he, fun x hx => ?_⟩; cases x with | inl _ => trivial | inr u => exact hall (.inr u) hx
    · rintro ⟨he, hall⟩; refine ⟨he, fun x hx => ?_⟩; cases x with | inl _ => trivial | inr u => exact hall (.inr u) hx
  have hsub0 : ∀ T : Finset (Fin v0), rg0.subEdgeCount T =
      (G0.edgeFinset.filter fun e => ∀ x ∈ e, x.elim (fun _ => True) (· ∈ T)).card := fun T => by
    dsimp only [RootedGraph.subEdgeCount, rg0]
    refine congrArg Finset.card (Finset.ext fun e => ?_)
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨he, hall⟩; refine ⟨he, fun x hx => ?_⟩; cases x with | inl _ => trivial | inr u => exact hall (.inr u) hx
    · rintro ⟨he, hall⟩; refine ⟨he, fun x hx => ?_⟩; cases x with | inl _ => trivial | inr u => exact hall (.inr u) hx
  let gH1 : GraphH1 a b := {
    v := v1
    hv_pos := hbal1.1
    rooted := rg1
    special := sp
    root_adj_special := hadj1
    balanced_eq := hbal1.2.2.1
    strict_balance := fun T hT hTu => by rw [hsub1 T]; exact hbal1.2.2.2 T hT hTu
  }
  let gH0 : GraphH0 a b gH1.v := {
    v := v0
    hv_pos := hbal0.1
    rooted := rg0
    r1_nbr := r1
    r2_nbr := r2
    r1_adj := hr1
    r2_adj := hr2
    balanced_eq := hbal0.2.2.1
    strict_balance := fun T hT hTu => by rw [hsub0 T]; exact hbal0.2.2.2 T hT hTu
  }
  have hIso : GraphIso gH1 gH0 := hiso_raw
  obtain ⟨C1, N1, _, hbound⟩ :=
    hH2 a b (by omega) hab v1 G1 sp hbal1.1 hbal1.2.1 hbal1.2.2.1 hbal1.2.2.2
  have hE1 : ∀ n : ℕ, N1 ≤ n →
      bernoulliProb (offDiagPairs n) ((n : ℝ) ^ (-(a : ℝ) / (b : ℝ)))
        (fun S => ∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 gH1 (mkGraph S) y).card) ≤ 1 / 12 := by
    intro n hn
    have hb_srg := hbound n hn
    have hpos : (0 : ℝ) < (a : ℝ) / (b : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hsub_srg :
        sparseRandomGraph n ((a : ℝ) / (b : ℝ)) hpos
          {G : SimpleGraph (Fin n) | ∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 gH1 G y).card} ≤
        ENNReal.ofReal (1 / 12) := by
      refine le_trans (MeasureTheory.measure_mono ?_) hb_srg
      intro G ⟨y, hy⟩
      refine ⟨y, ?_⟩
      have hcard_eq : (B1 gH1 G y).card =
          (Finset.univ.filter fun v => ∃ f : Fin 1 ⊕ Fin v1 ↪ Fin n,
            (∀ u w, G1.Adj u w → G.Adj (f u) (f w)) ∧ f (.inl 0) = y ∧ f (.inr sp) = v).card :=
        congrArg Finset.card (Finset.ext fun v => by
          simp only [mem_B1, R1, IsCopyH1, IsRootedCopy, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
      rwa [← hcard_eq]
    rw [sparseRandomGraph_eq_bernoulliProb n ((a : ℝ) / (b : ℝ)) hpos] at hsub_srg
    have hneg : -((a : ℝ) / (b : ℝ)) = -(a : ℝ) / (b : ℝ) := by ring
    rw [hneg] at hsub_srg
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hsub_srg
  obtain ⟨H0_all, hdich⟩ := parity_dichotomy hH3 hH4 ha hab gH1 gH0 hIso C1 N1 hE1
  let φ : Language.graph.Sentence := sentencePhi gH1 gH0 (towerL a)
  refine ⟨φ, fun limit htend => ?_⟩
  have hneg_eq : -α = -(a : ℝ) / (b : ℝ) := by rw [← hratio, neg_div]
  have hprob_eq : ∀ n : ℕ,
      sparseRandomGraph n α hα.1
        {G | @Language.Sentence.Realize Language.graph (Fin n) G.structure φ} =
      ENNReal.ofReal (bernoulliProb (offDiagPairs n) ((n : ℝ) ^ (-(a : ℝ) / (b : ℝ)))
        (fun S => @Language.Sentence.Realize Language.graph (Fin n) (mkGraph S).structure φ)) := by
    intro n
    rw [sparseRandomGraph_eq_bernoulliProb n α hα.1
      (fun G => @Language.Sentence.Realize Language.graph (Fin n) G.structure φ)]
    rw [hneg_eq]; rfl
  have hsub_even : Tendsto (fun m : ℕ => nSeq (2 * m)) atTop atTop :=
    nSeq_strictMono.tendsto_atTop.comp (tendsto_atTop_mono (fun m => by omega : ∀ m : ℕ, m ≤ 2 * m) tendsto_id)
  have hsub_odd : Tendsto (fun m : ℕ => nSeq (2 * m + 1)) atTop atTop :=
    nSeq_strictMono.tendsto_atTop.comp (tendsto_atTop_mono (fun m => by omega : ∀ m : ℕ, m ≤ 2 * m + 1) tendsto_id)
  have ht_even : Tendsto (fun m : ℕ => sparseRandomGraph (nSeq (2 * m)) α hα.1
      {G | @Language.Sentence.Realize Language.graph (Fin (nSeq (2 * m))) G.structure φ}) atTop (𝓝 limit) :=
    htend.comp hsub_even
  have ht_odd : Tendsto (fun m : ℕ => sparseRandomGraph (nSeq (2 * m + 1)) α hα.1
      {G | @Language.Sentence.Realize Language.graph (Fin (nSeq (2 * m + 1))) G.structure φ}) atTop (𝓝 limit) :=
    htend.comp hsub_odd
  have hge : ENNReal.ofReal (3 / 4 : ℝ) ≤ limit := by
    refine ge_of_tendsto ht_even ?_
    filter_upwards [Filter.eventually_ge_atTop H0_all] with m hm
    rw [hprob_eq (nSeq (2 * m))]
    exact ENNReal.ofReal_le_ofReal ((hdich (2 * m) (by omega)).1 ⟨m, by omega⟩)
  have hle : limit ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    refine le_of_tendsto ht_odd ?_
    filter_upwards [Filter.eventually_ge_atTop H0_all] with m hm
    rw [hprob_eq (nSeq (2 * m + 1))]
    exact ENNReal.ofReal_le_ofReal ((hdich (2 * m + 1) (by omega)).2 (by
      rintro ⟨k, hk⟩; omega))
  have hcontra : ENNReal.ofReal (3 / 4 : ℝ) ≤ ENNReal.ofReal (1 / 4 : ℝ) := hge.trans hle
  have hreal : (3 / 4 : ℝ) ≤ 1 / 4 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hcontra
  norm_num at hreal

end OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1
