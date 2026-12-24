import OMAReductions.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1

/-!
# Step H2: Upper Tail Bound on Maximum B1-Neighborhood Size (Event E1)

Proves that for any 1-rooted strictly balanced graph H1 with ratio a / b, there exist C1, N1
such that max_y |B1(y)| <= C1 * (Nat.log 2 n + 10) fails with probability <= 1 / 12 in
G(n, n^(-a/b)) for all n >= N1, via an Erdős-Rado sunflower decomposition and union bound.
-/

open FirstOrder Filter MeasureTheory Topology ShelahSpencerZeroOneLaw

namespace ShelahSpencerStepH2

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

private lemma bernoulliProb_exists_finset_le {α β : Type*} [DecidableEq α]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset β) (F : β → Finset α) (hsub : ∀ i ∈ I, F i ⊆ E) :
    bernoulliProb E p (fun S => ∃ i ∈ I, F i ⊆ S) ≤ ∑ i ∈ I, p ^ (F i).card := by
  calc
    bernoulliProb E p (fun S => ∃ i ∈ I, F i ⊆ S)
        ≤ ∑ i ∈ I, bernoulliProb E p (fun S => F i ⊆ S) :=
          bernoulliProb_exists_le E hp0 hp1 I _
    _ = ∑ i ∈ I, p ^ (F i).card :=
          Finset.sum_congr rfl fun i hi => bernoulliProb_subset_eq E (F i) (hsub i hi) p

private lemma card_emb_le_pow {α β : Type*} [Fintype α] [Fintype β] :
    Fintype.card (α ↪ β) ≤ (Fintype.card β) ^ (Fintype.card α) := by
  rw [Fintype.card_embedding_eq]
  exact Nat.descFactorial_le_pow _ _

/-- Number of embeddings f : Fin v ↪ Fin n agreeing with a fixed assignment on a subset T ⊆ Fin v
is at most n ^ (v - T.card). -/
private lemma rpow_neg_div_le_one {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(a : ℝ) / (b : ℝ)) ≤ 1 := by
  refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) ?_
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb_pos.le

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (g : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ I.biUnion g, f x ≤ ∑ i ∈ I, ∑ x ∈ g i, f x := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hun : ∑ x ∈ g i ∪ I.biUnion g, f x ≤ ∑ x ∈ g i, f x + ∑ x ∈ I.biUnion g, f x := by
      have h := Finset.sum_union_inter (s₁ := g i) (s₂ := I.biUnion g) (f := f)
      have hnn : 0 ≤ ∑ x ∈ g i ∩ I.biUnion g, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

private lemma card_emb_extending_le {v n : ℕ} (T : Finset (Fin v)) (g : Fin v → Fin n) :
    (Finset.univ.filter (fun f : Fin v ↪ Fin n => ∀ u ∈ T, f u = g u)).card ≤
      n ^ (v - T.card) := by
  classical
  let φ : (Fin v ↪ Fin n) → ({u : Fin v // u ∉ T} → Fin n) :=
    fun f u => f u.val
  have hinj : Set.InjOn φ (Finset.univ.filter (fun f : Fin v ↪ Fin n => ∀ u ∈ T, f u = g u)) := by
    intro f1 h1 f2 h2 heq
    have hf1 := (Finset.mem_filter.mp h1).2
    have hf2 := (Finset.mem_filter.mp h2).2
    ext u
    by_cases hu : u ∈ T
    · rw [hf1 u hu, hf2 u hu]
    · exact congrArg Fin.val (congrFun heq ⟨u, hu⟩)
  calc (Finset.univ.filter (fun f : Fin v ↪ Fin n => ∀ u ∈ T, f u = g u)).card
      = ((Finset.univ.filter (fun f : Fin v ↪ Fin n => ∀ u ∈ T, f u = g u)).image φ).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card ({u : Fin v // u ∉ T} → Fin n) := Finset.card_le_univ _
    _ = n ^ (Fintype.card {u : Fin v // u ∉ T}) := by simp [Fintype.card_fun]
    _ = n ^ (v - T.card) := by
        congr 1
        have h1 : Fintype.card {u : Fin v // u ∉ T} = Tᶜ.card := by
          rw [Fintype.card_of_subtype Tᶜ (fun u => by simp)]
        rw [h1, Finset.card_compl, Fintype.card_fin]

/-- Probability that there exist a root y, a copy f1 of H1 rooted at y, a subset T1 of size j,
and r - 1 further copies f2..fr of H1 rooted at y that share exactly f1(inr '' T1) pairwise
outside T1 is at most C * n ^ (-1). -/
private lemma prob_H1_sunflower_le {a b n : ℕ} (H1 : GraphH1 a b) (ha : 1 ≤ a) (hab : a < b)
    (hn : 1 ≤ n) (j : ℕ) (hj_pos : 1 ≤ j) (hj_lt : j < H1.v) :
    let r : ℕ := 2 * b + 1
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    let Cj : ℝ := (2 : ℝ) ^ H1.v * ((2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ)) ^ (r - 1)
    let SunEvent : Finset (Sym2 (Fin n)) → Prop := fun S =>
      ∃ (y : Fin n) (A : Finset (Fin n)) (fs : Fin r → (Fin 1 ⊕ Fin H1.v ↪ Fin n)),
        A.card = j ∧
        (∀ i : Fin r, fs i (.inl 0) = y ∧ rootedCopyEdges H1.rooted (fs i) ⊆ S) ∧
        (∀ i : Fin r, A ⊆ Finset.univ.image (fun u : Fin H1.v => fs i (.inr u))) ∧
        (∀ i1 i2 : Fin r, i1 ≠ i2 →
          ∀ u1 u2 : Fin H1.v, fs i1 (.inr u1) = fs i2 (.inr u2) → fs i1 (.inr u1) ∈ A)
    bernoulliProb (offDiagPairs n) p SunEvent ≤ Cj / (n : ℝ) := by
  classical
  intro r p Cj SunEvent
  have hb : 1 ≤ b := by omega
  have hr_ge : 3 ≤ r := by change 3 ≤ 2 * b + 1; omega
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha hb hn
  have hpe1 : p ^ H1.rooted.edgeCount = (n : ℝ) ^ (-(H1.v : ℝ)) :=
    rpow_balance_eq hb H1.balanced_eq hn
  -- Index tuple: (y, f0, T0, rest) where rest : Fin (r-1) → (Fin 1 ⊕ Fin H1.v ↪ Fin n)
  let GoodTuple := fun (t : (Fin 1 ⊕ Fin H1.v ↪ Fin n) × Finset (Fin H1.v) ×
      (Fin (r - 1) → (Fin 1 ⊕ Fin H1.v ↪ Fin n))) =>
    let f0 := t.1
    let T0 := t.2.1
    let rest := t.2.2
    let A := T0.image (fun u => f0 (.inr u))
    T0.card = j ∧
    (∀ k : Fin (r - 1), (rest k) (.inl 0) = f0 (.inl 0)) ∧
    (∀ k : Fin (r - 1), A ⊆ Finset.univ.image (fun u => rest k (.inr u))) ∧
    (∀ k : Fin (r - 1), ∀ u1 u2 : Fin H1.v, f0 (.inr u1) = rest k (.inr u2) → u1 ∈ T0) ∧
    (∀ k1 k2 : Fin (r - 1), k1 ≠ k2 → ∀ u1 u2 : Fin H1.v,
      rest k1 (.inr u1) = rest k2 (.inr u2) → rest k1 (.inr u1) ∈ A)
  let I : Finset ((Fin 1 ⊕ Fin H1.v ↪ Fin n) × Finset (Fin H1.v) ×
      (Fin (r - 1) → (Fin 1 ⊕ Fin H1.v ↪ Fin n))) :=
    Finset.univ.filter GoodTuple
  let EdgesOf := fun (t : (Fin 1 ⊕ Fin H1.v ↪ Fin n) × Finset (Fin H1.v) ×
      (Fin (r - 1) → (Fin 1 ⊕ Fin H1.v ↪ Fin n))) =>
    rootedCopyEdges H1.rooted t.1 ∪ Finset.univ.biUnion (fun k : Fin (r - 1) => rootedCopyEdges H1.rooted (t.2.2 k))
  have hsub_ev : bernoulliProb (offDiagPairs n) p SunEvent ≤
      bernoulliProb (offDiagPairs n) p (fun S => ∃ t ∈ I, EdgesOf t ⊆ S) := by
    refine bernoulliProb_mono _ hp0 hp1 fun S _ => ?_
    rintro ⟨y, A, fs, hAc, hfs, hAsub, hdisj⟩
    let f0 := fs ⟨0, by omega⟩
    let T0 : Finset (Fin H1.v) := Finset.univ.filter (fun u => f0 (.inr u) ∈ A)
    let rest : Fin (r - 1) → (Fin 1 ⊕ Fin H1.v ↪ Fin n) :=
      fun k => fs ⟨k.val + 1, by omega⟩
    have hA_eq : T0.image (fun u => f0 (.inr u)) = A := by
      ext w
      simp only [Finset.mem_image, T0, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hw
        rcases Finset.mem_image.mp (hAsub ⟨0, by omega⟩ hw) with ⟨u, _, rfl⟩
        exact ⟨u, hw, rfl⟩
    have hT0_card : T0.card = j := by
      rw [← hAc, ← hA_eq]
      symm
      exact Finset.card_image_of_injective _ (fun u1 u2 h => Sum.inr.inj (f0.injective h))
    refine ⟨(f0, T0, rest), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · refine ⟨hT0_card, ?_, ?_, ?_, ?_⟩
      · intro k; rw [(hfs ⟨k.val + 1, by omega⟩).1, (hfs ⟨0, by omega⟩).1]
      · intro k; rw [hA_eq]; exact hAsub ⟨k.val + 1, by omega⟩
      · intro k u1 u2 heq
        have hne : (⟨0, by omega⟩ : Fin r) ≠ ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := by
          intro h; have := congrArg Fin.val h; exact Nat.succ_ne_zero k.val this.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj _ _ hne u1 u2 heq⟩
      · intro k1 k2 hne u1 u2 heq
        rw [hA_eq]
        have hne' : (⟨k1.val + 1, Nat.add_lt_of_lt_sub k1.isLt⟩ : Fin r) ≠
            ⟨k2.val + 1, Nat.add_lt_of_lt_sub k2.isLt⟩ := by
          intro h; apply hne; apply Fin.ext
          exact Nat.succ.inj (congrArg Fin.val h)
        exact hdisj _ _ hne' u1 u2 heq
    · refine Finset.union_subset (hfs ⟨0, by omega⟩).2 ?_
      rw [Finset.biUnion_subset]
      intro k _; exact (hfs ⟨k.val + 1, by omega⟩).2
  have hEdges_sub : ∀ t ∈ I, EdgesOf t ⊆ offDiagPairs n := fun t _ =>
    Finset.union_subset (rootedCopyEdges_sub_offDiag _ _)
      (Finset.biUnion_subset.mpr fun _ _ => rootedCopyEdges_sub_offDiag _ _)
  -- Helper: cardinality lower bound on EdgesOf t via pairwise disjointness outside A
  have hcard_edges_ge : ∀ (f0 : Fin 1 ⊕ Fin H1.v ↪ Fin n) (T0 : Finset (Fin H1.v))
      (rest : Fin (r - 1) → (Fin 1 ⊕ Fin H1.v ↪ Fin n)),
      GoodTuple (f0, T0, rest) →
      H1.rooted.edgeCount + ∑ k : Fin (r - 1),
        (H1.rooted.edgeCount - H1.rooted.subEdgeCount (Finset.univ.filter fun u =>
          rest k (.inr u) ∈ T0.image (fun w => f0 (.inr w)))) ≤ (EdgesOf (f0, T0, rest)).card := by
    intro f0 T0 rest hg
    let A := T0.image (fun w => f0 (.inr w))
    let VA := insert (f0 (.inl 0)) A
    let Eext : Fin (r - 1) → Finset (Sym2 (Fin n)) := fun k =>
      (rootedCopyEdges H1.rooted (rest k)).filter (fun e => ∃ w ∈ e, w ∉ VA)
    have hdisj0 : ∀ k : Fin (r - 1), Disjoint (rootedCopyEdges H1.rooted f0) (Eext k) := by
      intro k; rw [Finset.disjoint_left]; intro e h1 h2
      rcases (Finset.mem_filter.mp h2).2 with ⟨w, hw, hw_not⟩
      rcases Finset.mem_image.mp h1 with ⟨e0, _, rfl⟩
      rcases Sym2.mem_map.mp hw with ⟨x, hx0, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨e1, _, heq⟩
      have hx_in : f0 x ∈ Sym2.map f0 e0 := Sym2.mem_map.mpr ⟨x, hx0, rfl⟩
      rw [← heq] at hx_in
      rcases Sym2.mem_map.mp hx_in with ⟨y, _, hy⟩
      cases x with
      | inl i =>
        have : i = 0 := Subsingleton.elim i 0; subst this
        exact hw_not (Finset.mem_insert_self _ _)
      | inr u1 =>
        cases y with
        | inl j0 =>
          have : j0 = 0 := Subsingleton.elim j0 0; subst this
          have := hy.symm.trans (hg.2.1 k)
          exact hw_not (by rw [this]; exact Finset.mem_insert_self _ _)
        | inr u2 =>
          have hu1 : u1 ∈ T0 := hg.2.2.2.1 k u1 u2 hy.symm
          exact hw_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u1, hu1, rfl⟩))
    have hdisj_k : Pairwise fun k1 k2 : Fin (r - 1) => Disjoint (Eext k1) (Eext k2) := by
      intro k1 k2 hne; rw [Finset.disjoint_left]; intro e h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨w, hw, hw_not⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨e1, _, rfl⟩
      rcases Sym2.mem_map.mp hw with ⟨x1, hx1m, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨e2, _, heq2⟩
      have hx1 : rest k1 x1 ∈ Sym2.map (rest k2) e2 := by
        rw [heq2]; exact Sym2.mem_map.mpr ⟨x1, hx1m, rfl⟩
      rcases Sym2.mem_map.mp hx1 with ⟨x2, _, hx2⟩
      cases x1 with
      | inl i =>
        have : i = 0 := Subsingleton.elim i 0; subst this
        rw [hg.2.1 k1] at hw_not; exact hw_not (Finset.mem_insert_self _ _)
      | inr u1 =>
        cases x2 with
        | inl i =>
          have : i = 0 := Subsingleton.elim i 0; subst this
          rw [← hx2, hg.2.1 k2] at hw_not; exact hw_not (Finset.mem_insert_self _ _)
        | inr u2 =>
          exact hw_not (Finset.mem_insert_of_mem (hg.2.2.2.2 k1 k2 hne u1 u2 hx2.symm))
    have hsub_tot : rootedCopyEdges H1.rooted f0 ∪ Finset.univ.biUnion Eext ⊆ EdgesOf (f0, T0, rest) := by
      refine Finset.union_subset (Finset.subset_union_left) ?_
      rw [Finset.biUnion_subset]; intro k _
      exact (Finset.filter_subset _ _).trans
        ((Finset.subset_biUnion_of_mem (fun k => rootedCopyEdges H1.rooted (rest k)) (Finset.mem_univ k)).trans
          Finset.subset_union_right)
    have hdisj_all : Disjoint (rootedCopyEdges H1.rooted f0) (Finset.univ.biUnion Eext) := by
      rw [Finset.disjoint_biUnion_right]; intro k _; exact hdisj0 k
    have hle := Finset.card_le_card hsub_tot
    rw [Finset.card_union_of_disjoint hdisj_all, card_rootedCopyEdges H1.rooted f0,
        Finset.card_biUnion (fun k1 _ k2 _ hne => hdisj_k hne)] at hle
    refine le_trans ?_ hle
    gcongr with k _
    have hcard_in := card_rootedCopyEdges_in_sub H1.rooted (rest k)
      (Finset.univ.filter fun u => rest k (.inr u) ∈ A)
    have hsplit : (Eext k).card +
        ((rootedCopyEdges H1.rooted (rest k)).filter (fun e => ∀ w ∈ e, w ∈ VA)).card =
        (rootedCopyEdges H1.rooted (rest k)).card := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := rootedCopyEdges H1.rooted (rest k)) (p := fun e => ∀ w ∈ e, w ∈ VA)
      have heq_f : (rootedCopyEdges H1.rooted (rest k)).filter (fun e => ¬∀ w ∈ e, w ∈ VA) = Eext k := by
        ext e; simp [Eext]
      rw [heq_f] at hc; linarith
    have hVA_eq : (Finset.univ.image (fun i : Fin 1 => rest k (.inl i))) ∪
        ((Finset.univ.filter fun u => rest k (.inr u) ∈ A).image (fun u => rest k (.inr u))) = VA := by
      ext w
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter, VA, Finset.mem_insert]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨u, hu, rfl⟩)
        · have : i = 0 := Subsingleton.elim i 0; subst this
          left; exact hg.2.1 k
        · right; exact hu
      · rintro (rfl | hw)
        · left; exact ⟨0, hg.2.1 k⟩
        · rcases Finset.mem_image.mp (hg.2.2.1 k hw) with ⟨u, _, rfl⟩
          right; exact ⟨u, hw, rfl⟩
    rw [card_rootedCopyEdges H1.rooted (rest k)] at hsplit
    have hsub_c : ((rootedCopyEdges H1.rooted (rest k)).filter (fun e => ∀ w ∈ e, w ∈ VA)).card =
        H1.rooted.subEdgeCount (Finset.univ.filter fun u => rest k (.inr u) ∈ A) := by
      have := hcard_in
      dsimp only at this
      rwa [hVA_eq] at this
    exact Nat.sub_le_iff_le_add.mpr (by rw [← hsub_c]; exact hsplit.symm.le)
  -- Bound the sum over t ∈ I using strict balance
  have hsingle_ext : ∀ (f0 : Fin 1 ⊕ Fin H1.v ↪ Fin n) (T0 : Finset (Fin H1.v)), T0.card = j →
      let A := T0.image (fun u => f0 (.inr u))
      let K := Finset.univ.filter (fun g : Fin 1 ⊕ Fin H1.v ↪ Fin n =>
        g (.inl 0) = f0 (.inl 0) ∧ A ⊆ Finset.univ.image (fun u => g (.inr u)))
      ∑ g ∈ K, p ^ (H1.rooted.edgeCount - H1.rooted.subEdgeCount
        (Finset.univ.filter fun u => g (.inr u) ∈ A)) ≤
        (2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
    intro f0 T0 hT0 A K
    have hA_card : A.card = j :=
      Finset.card_image_of_injective _ (fun u1 u2 h => Sum.inr.inj (f0.injective h)) |>.trans hT0
    let Tsets := (Finset.univ : Finset (Finset (Fin H1.v))).filter (fun T => T.card = j)
    have hsub_K : K ⊆ Tsets.biUnion (fun T => Finset.univ.filter (fun g : Fin 1 ⊕ Fin H1.v ↪ Fin n =>
        g (.inl 0) = f0 (.inl 0) ∧ T.image (fun u => g (.inr u)) = A)) := by
      intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      let T : Finset (Fin H1.v) := Finset.univ.filter (fun u => g (.inr u) ∈ A)
      have hTA : T.image (fun u => g (.inr u)) = A := by
        ext w; simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hw
          rcases Finset.mem_image.mp (hg'.2 hw) with ⟨u, _, rfl⟩
          exact ⟨u, hw, rfl⟩
      have hTc : T.card = j := by
        rw [← hA_card, ← hTA]
        symm
        exact Finset.card_image_of_injective _ (fun u1 u2 h => Sum.inr.inj (g.injective h))
      exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'.1, hTA⟩⟩
    have hterm_T : ∀ T ∈ Tsets,
        ∑ g ∈ Finset.univ.filter (fun g : Fin 1 ⊕ Fin H1.v ↪ Fin n =>
          g (.inl 0) = f0 (.inl 0) ∧ T.image (fun u => g (.inr u)) = A),
          p ^ (H1.rooted.edgeCount - H1.rooted.subEdgeCount
            (Finset.univ.filter fun u => g (.inr u) ∈ A)) ≤
        (H1.v.factorial : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by
      intro T hT
      have hTc : T.card = j := (Finset.mem_filter.mp hT).2
      have hset_eq : ∀ g : Fin 1 ⊕ Fin H1.v ↪ Fin n,
          g (.inl 0) = f0 (.inl 0) ∧ T.image (fun u => g (.inr u)) = A →
          Finset.univ.filter (fun u => g (.inr u) ∈ A) = T := by
        intro g ⟨_, hTA⟩
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hTA, Finset.mem_image]
        exact ⟨fun ⟨w, hw, heq⟩ => (Sum.inr.inj (g.injective heq)) ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩
      let S_g := Finset.univ.filter (fun g : Fin 1 ⊕ Fin H1.v ↪ Fin n =>
        g (.inl 0) = f0 (.inl 0) ∧ T.image (fun u => g (.inr u)) = A)
      have hcard_Sg : S_g.card ≤ H1.v.factorial * n ^ (H1.v - j) := by
        let As : Finset (T → Fin n) :=
          Finset.univ.filter (fun h => Function.Injective h ∧ Finset.univ.image h = A)
        have hAs_card : As.card ≤ H1.v.factorial := by
          have hbij : As.card ≤ j.factorial := by
            let eT : Fin j ≃ T := (Fintype.equivFinOfCardEq (by simp [hTc])).symm
            let eA : Fin j ≃ A := (Fintype.equivFinOfCardEq (by simp [hA_card])).symm
            let φ : (T → Fin n) → (Fin j → Fin j) := fun h i =>
              if hh : h (eT i) ∈ A then eA.symm ⟨h (eT i), hh⟩ else ⟨0, by omega⟩
            have hinj : Set.InjOn φ As := by
              intro h1 h1m h2 h2m heq
              funext u
              have h1im := (Finset.mem_filter.mp h1m).2.2
              have h2im := (Finset.mem_filter.mp h2m).2.2
              have hm1 : h1 u ∈ A := by rw [← h1im]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
              have hm2 : h2 u ∈ A := by rw [← h2im]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
              have hval := congrFun heq (eT.symm u)
              simp only [φ, Equiv.apply_symm_apply, hm1, hm2, dite_true] at hval
              have := eA.symm.injective hval
              exact congrArg Subtype.val this
            have hmem_perm : ∀ h ∈ As, Function.Injective (φ h) := by
              intro h hm i1 i2 heq
              have h1im := (Finset.mem_filter.mp hm).2.2
              have hhinj := (Finset.mem_filter.mp hm).2.1
              have hm1 : h (eT i1) ∈ A := by rw [← h1im]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
              have hm2 : h (eT i2) ∈ A := by rw [← h1im]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
              simp only [φ, hm1, hm2, dite_true] at heq
              have := congrArg Subtype.val (eA.symm.injective heq)
              exact eT.injective (hhinj this)
            let coePerm : Equiv.Perm (Fin j) → (Fin j → Fin j) := fun σ i => σ i
            have hsub_perm : As.image φ ⊆ (Finset.univ : Finset (Equiv.Perm (Fin j))).image coePerm := by
              intro f hf
              rcases Finset.mem_image.mp hf with ⟨h, hh, rfl⟩
              have hbij_f : Function.Bijective (φ h) :=
                (Finite.injective_iff_bijective).mp (hmem_perm h hh)
              exact Finset.mem_image.mpr ⟨Equiv.ofBijective _ hbij_f, Finset.mem_univ _, rfl⟩
            calc As.card = (As.image φ).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ ((Finset.univ : Finset (Equiv.Perm (Fin j))).image coePerm).card :=
                  Finset.card_le_card hsub_perm
              _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin j))).card := Finset.card_image_le
              _ = j.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          exact le_trans hbij (Nat.factorial_le (le_of_lt hj_lt))
        have hfib : S_g ⊆ As.biUnion (fun h =>
            Finset.univ.filter (fun g : Fin 1 ⊕ Fin H1.v ↪ Fin n =>
              g (.inl 0) = f0 (.inl 0) ∧ ∀ u : T, g (.inr u.val) = h u)) := by
          intro g hg
          have hg' := (Finset.mem_filter.mp hg).2
          let h : T → Fin n := fun u => g (.inr u.val)
          have hh_mem : h ∈ As := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · intro u1 u2 heq; exact Subtype.ext (Sum.inr.inj (g.injective heq))
            · rw [← hg'.2]; ext w; simp [h]
          exact Finset.mem_biUnion.mpr ⟨h, hh_mem,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'.1, fun _ => rfl⟩⟩
        calc S_g.card
            ≤ ∑ h ∈ As, (Finset.univ.filter (fun g : Fin 1 ⊕ Fin H1.v ↪ Fin n =>
                g (.inl 0) = f0 (.inl 0) ∧ ∀ u : T, g (.inr u.val) = h u)).card :=
              le_trans (Finset.card_le_card hfib) Finset.card_biUnion_le
          _ ≤ ∑ _h ∈ As, n ^ (H1.v - j) := by
              refine Finset.sum_le_sum fun h _ => ?_
              let g_ext : Fin H1.v → Fin n := fun u => if hu : u ∈ T then h ⟨u, hu⟩ else f0 (.inl 0)
              let φ : (Fin 1 ⊕ Fin H1.v ↪ Fin n) → (Fin H1.v ↪ Fin n) :=
                fun g => ⟨fun u => g (.inr u), fun u1 u2 heq => Sum.inr.inj (g.injective heq)⟩
              have hinj : Set.InjOn φ (Finset.univ.filter (fun g : Fin 1 ⊕ Fin H1.v ↪ Fin n =>
                  g (.inl 0) = f0 (.inl 0) ∧ ∀ u : T, g (.inr u.val) = h u)) := by
                intro g1 h1 g2 h2 heq
                have hg1 := (Finset.mem_filter.mp h1).2.1
                have hg2 := (Finset.mem_filter.mp h2).2.1
                ext x; cases x with
                | inl i =>
                  have : i = 0 := Subsingleton.elim i 0; subst this; rw [hg1, hg2]
                | inr u =>
                  exact congrArg Fin.val (congrFun (congrArg DFunLike.coe heq) u)
              have hsub_e : (Finset.univ.filter (fun g : Fin 1 ⊕ Fin H1.v ↪ Fin n =>
                  g (.inl 0) = f0 (.inl 0) ∧ ∀ u : T, g (.inr u.val) = h u)).image φ ⊆
                  Finset.univ.filter (fun f : Fin H1.v ↪ Fin n => ∀ u ∈ T, f u = g_ext u) := by
                intro f hf
                rcases Finset.mem_image.mp hf with ⟨g, hg, rfl⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
                simp only [φ, g_ext, hu, dite_true, Function.Embedding.coeFn_mk]
                exact (Finset.mem_filter.mp hg).2.2 ⟨u, hu⟩
              calc _ = ((Finset.univ.filter _).image φ).card := (Finset.card_image_of_injOn hinj).symm
                _ ≤ (Finset.univ.filter (fun f : Fin H1.v ↪ Fin n => ∀ u ∈ T, f u = g_ext u)).card :=
                    Finset.card_le_card hsub_e
                _ ≤ n ^ (H1.v - T.card) := card_emb_extending_le T g_ext
                _ = n ^ (H1.v - j) := by rw [hTc]
          _ = As.card * n ^ (H1.v - j) := by simp
          _ ≤ H1.v.factorial * n ^ (H1.v - j) := Nat.mul_le_mul_right _ hAs_card
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hT_ne_univ : T ≠ Finset.univ := by
        intro heq; rw [heq, Finset.card_univ, Fintype.card_fin] at hTc; omega
      have hstrict := H1.strict_balance T hT_ne hT_ne_univ
      have hsub_le : H1.rooted.subEdgeCount T ≤ H1.rooted.edgeCount := by
        unfold RootedGraph.subEdgeCount RootedGraph.edgeCount
        convert Finset.card_le_card (Finset.filter_subset _ _)
      have hpow := rpow_strict_balance_le hb H1.balanced_eq hn (le_of_lt hj_lt) hsub_le (by rw [← hTc]; exact hstrict)
      calc
        ∑ g ∈ S_g, p ^ (H1.rooted.edgeCount - H1.rooted.subEdgeCount
            (Finset.univ.filter fun u => g (.inr u) ∈ A))
            = ∑ _g ∈ S_g, p ^ (H1.rooted.edgeCount - H1.rooted.subEdgeCount T) := by
              refine Finset.sum_congr rfl fun g hg => ?_
              rw [hset_eq g (Finset.mem_filter.mp hg).2]
        _ = (S_g.card : ℝ) * p ^ (H1.rooted.edgeCount - H1.rooted.subEdgeCount T) := by simp
        _ ≤ (H1.v.factorial : ℝ) * ((n : ℝ) ^ (H1.v - j) * p ^ (H1.rooted.edgeCount - H1.rooted.subEdgeCount T)) := by
              have hc : (S_g.card : ℝ) ≤ (H1.v.factorial : ℝ) * (n : ℝ) ^ (H1.v - j) := by
                exact_mod_cast hcard_Sg
              calc (S_g.card : ℝ) * p ^ _
                  ≤ (H1.v.factorial : ℝ) * (n : ℝ) ^ (H1.v - j) * p ^ _ :=
                    mul_le_mul_of_nonneg_right hc (pow_nonneg hp0 _)
                _ = _ := by ring
        _ ≤ (H1.v.factorial : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    calc
      ∑ g ∈ K, p ^ (H1.rooted.edgeCount - H1.rooted.subEdgeCount
          (Finset.univ.filter fun u => g (.inr u) ∈ A))
          ≤ ∑ g ∈ Tsets.biUnion (fun T => Finset.univ.filter (fun g : Fin 1 ⊕ Fin H1.v ↪ Fin n =>
              g (.inl 0) = f0 (.inl 0) ∧ T.image (fun u => g (.inr u)) = A)),
              p ^ (H1.rooted.edgeCount - H1.rooted.subEdgeCount
                (Finset.univ.filter fun u => g (.inr u) ∈ A)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_K (fun _ _ _ => pow_nonneg hp0 _)
      _ ≤ ∑ T ∈ Tsets, ∑ g ∈ Finset.univ.filter (fun g : Fin 1 ⊕ Fin H1.v ↪ Fin n =>
              g (.inl 0) = f0 (.inl 0) ∧ T.image (fun u => g (.inr u)) = A),
              p ^ (H1.rooted.edgeCount - H1.rooted.subEdgeCount
                (Finset.univ.filter fun u => g (.inr u) ∈ A)) :=
            finset_sum_biUnion_le _ _ _ (fun _ => pow_nonneg hp0 _)
      _ ≤ ∑ _T ∈ Tsets, (H1.v.factorial : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) :=
            Finset.sum_le_sum hterm_T
      _ = (Tsets.card : ℝ) * ((H1.v.factorial : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by simp
      _ ≤ (2 : ℝ) ^ H1.v * ((H1.v.factorial : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
            have hle : Tsets.card ≤ (Finset.univ : Finset (Finset (Fin H1.v))).card :=
              Finset.card_le_univ _
            have h2v : (Finset.univ : Finset (Finset (Fin H1.v))).card = 2 ^ H1.v := by
              simp [Fintype.card_finset]
            exact_mod_cast hle.trans h2v.le
      _ = (2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ)) := by ring
  -- Now finish via union bound over I
  have hbound : ∑ t ∈ I, p ^ (EdgesOf t).card ≤ Cj / (n : ℝ) := by
    let Tsets := (Finset.univ : Finset (Finset (Fin H1.v))).filter (fun T => T.card = j)
    let Kof : (Fin 1 ⊕ Fin H1.v ↪ Fin n) → Finset (Fin H1.v) → Finset (Fin 1 ⊕ Fin H1.v ↪ Fin n) :=
      fun f0 T0 => Finset.univ.filter (fun g =>
        g (.inl 0) = f0 (.inl 0) ∧
        T0.image (fun u => f0 (.inr u)) ⊆ Finset.univ.image (fun u => g (.inr u)))
    let wOf : (Fin 1 ⊕ Fin H1.v ↪ Fin n) → Finset (Fin H1.v) → (Fin 1 ⊕ Fin H1.v ↪ Fin n) → ℝ :=
      fun f0 T0 g => p ^ (H1.rooted.edgeCount - H1.rooted.subEdgeCount
        (Finset.univ.filter fun u => g (.inr u) ∈ T0.image (fun w => f0 (.inr w))))
    have hstep1 : ∑ t ∈ I, p ^ (EdgesOf t).card ≤
        ∑ f0 : Fin 1 ⊕ Fin H1.v ↪ Fin n, ∑ T0 ∈ Tsets,
          p ^ H1.rooted.edgeCount * ∏ _k : Fin (r - 1), ∑ g ∈ Kof f0 T0, wOf f0 T0 g := by
      have hterm_le : ∀ t ∈ I, p ^ (EdgesOf t).card ≤
          p ^ H1.rooted.edgeCount * ∏ k : Fin (r - 1), wOf t.1 t.2.1 (t.2.2 k) := by
        intro t ht
        have hg := (Finset.mem_filter.mp ht).2
        have hce := hcard_edges_ge t.1 t.2.1 t.2.2 hg
        have hp_le := pow_le_pow_of_le_one hp0 hp1 hce
        simpa [pow_add, Finset.prod_pow_eq_pow_sum, wOf] using hp_le
      calc
        ∑ t ∈ I, p ^ (EdgesOf t).card
            ≤ ∑ t ∈ I, p ^ H1.rooted.edgeCount * ∏ k : Fin (r - 1), wOf t.1 t.2.1 (t.2.2 k) :=
              Finset.sum_le_sum hterm_le
        _ ≤ ∑ f0 : Fin 1 ⊕ Fin H1.v ↪ Fin n, ∑ T0 ∈ Tsets,
              ∑ rest ∈ Fintype.piFinset (fun _ : Fin (r - 1) => Kof f0 T0),
                p ^ H1.rooted.edgeCount * ∏ k : Fin (r - 1), wOf f0 T0 (rest k) := by
              have hsub_I : I ⊆ Finset.univ.biUnion (fun f0 =>
                  Tsets.biUnion (fun T0 =>
                    (Fintype.piFinset (fun _ : Fin (r - 1) => Kof f0 T0)).image (fun rest => (f0, T0, rest)))) := by
                intro t ht
                have hg := (Finset.mem_filter.mp ht).2
                refine Finset.mem_biUnion.mpr ⟨t.1, Finset.mem_univ _,
                  Finset.mem_biUnion.mpr ⟨t.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.1⟩,
                    Finset.mem_image.mpr ⟨t.2.2, Fintype.mem_piFinset.mpr fun k =>
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.2.1 k, hg.2.2.1 k⟩, by cases t; rfl⟩⟩⟩
              have hnn : ∀ t : (Fin 1 ⊕ Fin H1.v ↪ Fin n) × Finset (Fin H1.v) ×
                    (Fin (r - 1) → (Fin 1 ⊕ Fin H1.v ↪ Fin n)),
                  0 ≤ p ^ H1.rooted.edgeCount * ∏ k : Fin (r - 1), wOf t.1 t.2.1 (t.2.2 k) :=
                fun _ => mul_nonneg (pow_nonneg hp0 _) (Finset.prod_nonneg fun _ _ => pow_nonneg hp0 _)
              calc ∑ t ∈ I, p ^ H1.rooted.edgeCount * ∏ k : Fin (r - 1), wOf t.1 t.2.1 (t.2.2 k)
                  ≤ ∑ t ∈ Finset.univ.biUnion (fun f0 => Tsets.biUnion (fun T0 =>
                      (Fintype.piFinset (fun _ : Fin (r - 1) => Kof f0 T0)).image (fun rest => (f0, T0, rest)))),
                      p ^ H1.rooted.edgeCount * ∏ k : Fin (r - 1), wOf t.1 t.2.1 (t.2.2 k) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_I fun t _ _ => hnn t
                _ ≤ ∑ f0 : Fin 1 ⊕ Fin H1.v ↪ Fin n, ∑ t ∈ Tsets.biUnion (fun T0 =>
                      (Fintype.piFinset (fun _ : Fin (r - 1) => Kof f0 T0)).image (fun rest => (f0, T0, rest))),
                      p ^ H1.rooted.edgeCount * ∏ k : Fin (r - 1), wOf t.1 t.2.1 (t.2.2 k) :=
                    finset_sum_biUnion_le _ _ _ hnn
                _ ≤ ∑ f0 : Fin 1 ⊕ Fin H1.v ↪ Fin n, ∑ T0 ∈ Tsets,
                      ∑ t ∈ (Fintype.piFinset (fun _ : Fin (r - 1) => Kof f0 T0)).image (fun rest => (f0, T0, rest)),
                        p ^ H1.rooted.edgeCount * ∏ k : Fin (r - 1), wOf t.1 t.2.1 (t.2.2 k) :=
                    Finset.sum_le_sum fun _ _ => finset_sum_biUnion_le _ _ _ hnn
                _ ≤ ∑ f0 : Fin 1 ⊕ Fin H1.v ↪ Fin n, ∑ T0 ∈ Tsets,
                      ∑ rest ∈ Fintype.piFinset (fun _ : Fin (r - 1) => Kof f0 T0),
                        p ^ H1.rooted.edgeCount * ∏ k : Fin (r - 1), wOf f0 T0 (rest k) := by
                    refine Finset.sum_le_sum fun f0 _ => Finset.sum_le_sum fun T0 _ => ?_
                    rw [Finset.sum_image (fun r1 _ r2 _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)]
        _ = ∑ f0 : Fin 1 ⊕ Fin H1.v ↪ Fin n, ∑ T0 ∈ Tsets,
              p ^ H1.rooted.edgeCount * ∏ _k : Fin (r - 1), ∑ g ∈ Kof f0 T0, wOf f0 T0 g := by
              refine Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun T0 _ => ?_
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.prod_sum (s := (Finset.univ : Finset (Fin (r - 1))))
                  (t := fun _ => Kof f0 T0) (f := fun _ g => wOf f0 T0 g)]
              refine Finset.sum_bij (fun rest _ => fun k _ => rest k) ?_ ?_ ?_ ?_
              · intro rest hr
                exact Finset.mem_pi.mpr fun k _ => (Fintype.mem_piFinset.mp hr) k
              · intro r1 _ r2 _ h; funext k; exact congrFun (congrFun h k) (Finset.mem_univ k)
              · intro g hg
                exact ⟨fun k => g k (Finset.mem_univ k),
                  Fintype.mem_piFinset.mpr fun k => Finset.mem_pi.mp hg k (Finset.mem_univ k), rfl⟩
              · intro rest _; exact (Finset.prod_attach _ _).symm
    have hprod_le : ∀ f0 : Fin 1 ⊕ Fin H1.v ↪ Fin n, ∀ T0 ∈ Tsets,
        ∏ _k : Fin (r - 1), ∑ g ∈ Kof f0 T0, wOf f0 T0 g ≤
          ((2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ)) ^ (r - 1) * (n : ℝ) ^ (-(2 : ℝ)) := by
      intro f0 T0 hT0
      have hTc : T0.card = j := (Finset.mem_filter.mp hT0).2
      have h1 := hsingle_ext f0 T0 hTc
      calc
        ∏ _k : Fin (r - 1), ∑ g ∈ Kof f0 T0, wOf f0 T0 g
            = (∑ g ∈ Kof f0 T0, wOf f0 T0 g) ^ (r - 1) := by simp
        _ ≤ ((2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ (r - 1) :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => pow_nonneg hp0 _) h1 _
        _ = ((2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ)) ^ (r - 1) *
              ((n : ℝ) ^ (-(1 : ℝ) / (b : ℝ))) ^ (r - 1) := mul_pow _ _ _
        _ = ((2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ)) ^ (r - 1) * (n : ℝ) ^ (-(2 : ℝ)) := by
              congr 1
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
              have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
              rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
              congr 1
              have hr1 : ((r - 1 : ℕ) : ℝ) = 2 * (b : ℝ) := by
                have : r - 1 = 2 * b := by omega
                exact_mod_cast this
              rw [hr1]; field_simp [hb_pos.ne']
    have hcard_f0 : (Fintype.card (Fin 1 ⊕ Fin H1.v ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ (1 + H1.v) := by
      have h := card_emb_le_pow (α := Fin 1 ⊕ Fin H1.v) (β := Fin n)
      simp only [Fintype.card_sum, Fintype.card_fin] at h
      exact_mod_cast h
    have hTsets_card : (Tsets.card : ℝ) ≤ (2 : ℝ) ^ H1.v := by
      have hle : Tsets.card ≤ (Finset.univ : Finset (Finset (Fin H1.v))).card := Finset.card_le_univ _
      have h2v : (Finset.univ : Finset (Finset (Fin H1.v))).card = 2 ^ H1.v := by
        simp [Fintype.card_finset]
      exact_mod_cast hle.trans h2v.le
    calc
      ∑ t ∈ I, p ^ (EdgesOf t).card
          ≤ ∑ f0 : Fin 1 ⊕ Fin H1.v ↪ Fin n, ∑ T0 ∈ Tsets,
              p ^ H1.rooted.edgeCount *
                (((2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ)) ^ (r - 1) * (n : ℝ) ^ (-(2 : ℝ))) :=
            le_trans hstep1 (Finset.sum_le_sum fun f0 _ => Finset.sum_le_sum fun T0 hT0 =>
              mul_le_mul_of_nonneg_left (hprod_le f0 T0 hT0) (pow_nonneg hp0 _))
      _ = (Fintype.card (Fin 1 ⊕ Fin H1.v ↪ Fin n) : ℝ) * (Tsets.card : ℝ) *
            ((n : ℝ) ^ (-(H1.v : ℝ)) *
              (((2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ)) ^ (r - 1) * (n : ℝ) ^ (-(2 : ℝ)))) := by
            rw [hpe1]; simp [mul_assoc]
      _ ≤ (n : ℝ) ^ (1 + H1.v) * (2 : ℝ) ^ H1.v *
            ((n : ℝ) ^ (-(H1.v : ℝ)) *
              (((2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ)) ^ (r - 1) * (n : ℝ) ^ (-(2 : ℝ)))) := by
            have hnn : 0 ≤ (n : ℝ) ^ (-(H1.v : ℝ)) *
                (((2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ)) ^ (r - 1) * (n : ℝ) ^ (-(2 : ℝ))) := by
              positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hcard_f0 hTsets_card (Nat.cast_nonneg _) (by positivity)) hnn
      _ = Cj * ((n : ℝ) ^ (1 + H1.v) * (n : ℝ) ^ (-(H1.v : ℝ)) * (n : ℝ) ^ (-(2 : ℝ))) := by
            simp only [Cj]; ring
      _ = Cj / (n : ℝ) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            rw [← Real.rpow_natCast (n : ℝ) (1 + H1.v), ← Real.rpow_add hn_pos,
                ← Real.rpow_add hn_pos]
            have hexp : ((1 + H1.v : ℕ) : ℝ) + -(H1.v : ℝ) + -(2 : ℝ) = -1 := by
              push_cast; ring
            rw [hexp, Real.rpow_neg_one, div_eq_mul_inv]
  exact le_trans hsub_ev (le_trans (bernoulliProb_exists_finset_le _ hp0 hp1 I EdgesOf hEdges_sub) hbound)

/-- Probability that there exist y and K pairwise interior-disjoint copies of H1 rooted at y
is at most 1 / n for K = Nat.log 2 n + 10 and n ≥ 1. -/
private lemma prob_H1_disjoint_le {a b n : ℕ} (H1 : GraphH1 a b) (ha : 1 ≤ a) (hab : a < b)
    (hn : 1 ≤ n) :
    let K : ℕ := Nat.log 2 n + 10
    let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
    let DisjEvent : Finset (Sym2 (Fin n)) → Prop := fun S =>
      ∃ (y : Fin n) (fs : Fin K → (Fin 1 ⊕ Fin H1.v ↪ Fin n)),
        (∀ i : Fin K, fs i (.inl 0) = y ∧ rootedCopyEdges H1.rooted (fs i) ⊆ S) ∧
        (∀ i1 i2 : Fin K, i1 ≠ i2 → ∀ u1 u2 : Fin H1.v, fs i1 (.inr u1) ≠ fs i2 (.inr u2))
    bernoulliProb (offDiagPairs n) p DisjEvent ≤ 1 / (n : ℝ) := by
  classical
  intro K p DisjEvent
  have hb : 1 ≤ b := by omega
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha hb hn
  have hpe1 : p ^ H1.rooted.edgeCount = (n : ℝ) ^ (-(H1.v : ℝ)) :=
    rpow_balance_eq hb H1.balanced_eq hn
  -- Unordered sets of K pairwise interior-disjoint copies rooted at y
  let CopySet := Finset (Fin 1 ⊕ Fin H1.v ↪ Fin n)
  let IsGoodSet : Fin n → CopySet → Prop := fun y F =>
    F.card = K ∧
    (∀ f ∈ F, f (.inl 0) = y) ∧
    (∀ f1 ∈ F, ∀ f2 ∈ F, f1 ≠ f2 → ∀ u1 u2 : Fin H1.v, f1 (.inr u1) ≠ f2 (.inr u2))
  let GoodPairs : Finset (Fin n × CopySet) :=
    Finset.univ.filter (fun p => IsGoodSet p.1 p.2)
  let EdgesSet : (Fin n × CopySet) → Finset (Sym2 (Fin n)) :=
    fun p => p.2.biUnion (fun f => rootedCopyEdges H1.rooted f)
  have hsub_ev : bernoulliProb (offDiagPairs n) p DisjEvent ≤
      bernoulliProb (offDiagPairs n) p (fun S => ∃ q ∈ GoodPairs, EdgesSet q ⊆ S) := by
    refine bernoulliProb_mono _ hp0 hp1 fun S _ => ?_
    rintro ⟨y, fs, hfs, hdisj⟩
    have hfs_inj : Function.Injective fs := by
      intro i1 i2 heq
      by_contra hne
      let u0 : Fin H1.v := ⟨0, H1.hv_pos⟩
      have := congrFun (congrArg DFunLike.coe heq) (.inr u0)
      exact hdisj i1 i2 hne u0 u0 this
    let F : CopySet := Finset.univ.image fs
    refine ⟨(y, F), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ hfs_inj, Finset.card_univ, Fintype.card_fin]
    · intro f hf
      rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
      exact (hfs i).1
    · intro f1 h1 f2 h2 hne u1 u2
      rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i2, _, rfl⟩
      exact hdisj i1 i2 (fun h => hne (congrArg fs h)) u1 u2
    · rw [Finset.biUnion_subset]
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
      exact (hfs i).2
  have hEdges_sub : ∀ q ∈ GoodPairs, EdgesSet q ⊆ offDiagPairs n := fun _ _ =>
    Finset.biUnion_subset.mpr fun _ _ => rootedCopyEdges_sub_offDiag _ _
  have hcard_Edges : ∀ q ∈ GoodPairs, (EdgesSet q).card = K * H1.rooted.edgeCount := by
    intro ⟨y, F⟩ hq
    have hg := (Finset.mem_filter.mp hq).2
    rw [show EdgesSet (y, F) = F.biUnion (fun f => rootedCopyEdges H1.rooted f) from rfl,
        Finset.card_biUnion]
    · simp_rw [card_rootedCopyEdges]; rw [Finset.sum_const, hg.1, smul_eq_mul]
    · intro f1 h1 f2 h2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨e1, he1m, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨e2, he2m, heq⟩
      induction e1 using Sym2.ind with
      | _ x1 y1 =>
        have hnot_both_root : ¬(∃ i j : Fin 1, x1 = .inl i ∧ y1 = .inl j) := by
          rintro ⟨i, j, rfl, rfl⟩
          exact H1.rooted.no_root_edge i j (H1.rooted.graph.mem_edgeFinset.mp he1m)
        have hhas_int : (∃ u1 : Fin H1.v, x1 = .inr u1) ∨ (∃ u1 : Fin H1.v, y1 = .inr u1) := by
          cases x1 with
          | inl i =>
            cases y1 with
            | inl j => exact (hnot_both_root ⟨i, j, rfl, rfl⟩).elim
            | inr u1 => right; exact ⟨u1, rfl⟩
          | inr u1 => left; exact ⟨u1, rfl⟩
        have hmem_e : ∀ u1 : Fin H1.v, f1 (.inr u1) ∈ Sym2.map f1 s(x1, y1) → False := by
          intro u1 hm
          rw [← heq] at hm
          rcases Sym2.mem_map.mp hm with ⟨z, _, hz⟩
          cases z with
          | inl j =>
            have : j = 0 := Subsingleton.elim j 0; subst this
            have := hz.symm.trans (hg.2.1 f2 h2)
            rw [← hg.2.1 f1 h1] at this
            cases f1.injective this
          | inr u2 => exact hg.2.2 f1 h1 f2 h2 hne u1 u2 hz.symm
        rcases hhas_int with ⟨u1, rfl⟩ | ⟨u1, rfl⟩
        · exact hmem_e u1 (by simp)
        · exact hmem_e u1 (by simp)
  -- Each good set F corresponds to K! distinct injective tuples fs : Fin K → rooted-at-y embeddings
  have hcard_Good_mul : GoodPairs.card * K.factorial ≤ n * (n ^ H1.v) ^ K := by
    let Ey : Fin n → Finset (Fin 1 ⊕ Fin H1.v ↪ Fin n) :=
      fun y => Finset.univ.filter (fun f => f (.inl 0) = y)
    have hEy_card : ∀ y : Fin n, (Ey y).card ≤ n ^ H1.v := by
      intro y
      let φ : (Fin 1 ⊕ Fin H1.v ↪ Fin n) → (Fin H1.v ↪ Fin n) :=
        fun f => ⟨fun u => f (.inr u), fun u1 u2 heq => Sum.inr.inj (f.injective heq)⟩
      have hinj : Set.InjOn φ (Ey y) := by
        intro f1 h1 f2 h2 heq
        ext x; cases x with
        | inl i =>
          have : i = 0 := Subsingleton.elim i 0; subst this
          rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        | inr u =>
          exact congrArg Fin.val (congrArg (fun g : Fin H1.v ↪ Fin n => g u) heq)
      calc (Ey y).card = ((Ey y).image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin H1.v ↪ Fin n) := Finset.card_le_univ _
        _ ≤ n ^ H1.v := by simpa using card_emb_le_pow (α := Fin H1.v) (β := Fin n)
    have hsum_y : ∀ y : Fin n,
        (Finset.univ.filter (fun F : CopySet => IsGoodSet y F)).card * K.factorial ≤ (n ^ H1.v) ^ K := by
      intro y
      let Gy := Finset.univ.filter (fun F : CopySet => IsGoodSet y F)
      let Tuples := fun F : CopySet =>
        Finset.univ.filter (fun e : Fin K ↪ Fin 1 ⊕ Fin H1.v ↪ Fin n => Finset.univ.image e = F)
      have hcard_T : ∀ F ∈ Gy, (Tuples F).card = K.factorial := by
        intro F hF
        have hFc : F.card = K := (Finset.mem_filter.mp hF).2.1
        let eF : Fin K ≃ F := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hFc])).symm
        let ψ : Equiv.Perm (Fin K) → (Fin K ↪ Fin 1 ⊕ Fin H1.v ↪ Fin n) :=
          fun σ => ⟨fun i => (eF (σ i)).val, fun i1 i2 h => σ.injective (eF.injective (Subtype.ext h))⟩
        have hbij : (Finset.univ : Finset (Equiv.Perm (Fin K))).image ψ = Tuples F := by
          ext e
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Tuples, Finset.mem_filter]
          constructor
          · rintro ⟨σ, rfl⟩
            ext f
            simp only [Finset.mem_image, Finset.mem_univ, true_and, ψ, Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨i, hi⟩ => hi ▸ (eF (σ i)).property,
                   fun hf => ⟨σ.symm (eF.symm ⟨f, hf⟩), by
                     change (eF (σ (σ.symm (eF.symm ⟨f, hf⟩)))).val = f
                     simp only [Equiv.apply_symm_apply]⟩⟩
          · intro him
            have hmem : ∀ i : Fin K, e i ∈ F := fun i => by rw [← him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
            let g : Fin K → Fin K := fun i => eF.symm ⟨e i, hmem i⟩
            have hg_inj : Function.Injective g := fun i1 i2 h => e.injective (by
              have := congrArg (fun x => (eF x).val) h
              simpa [g] using this)
            have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
            refine ⟨Equiv.ofBijective g hg_bij, ?_⟩
            ext i; simp only [ψ, g, Function.Embedding.coeFn_mk, Equiv.ofBijective_apply,
              Equiv.apply_symm_apply]
        rw [← hbij, Finset.card_image_of_injective]
        · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        · intro σ1 σ2 h
          ext i
          have := congrFun (congrArg DFunLike.coe h) i
          simpa [ψ] using congrArg (fun x => x.val) (eF.injective (Subtype.ext this))
      have hdisj_T : Set.PairwiseDisjoint (Gy : Set CopySet) Tuples := by
        intro F1 _ F2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hcard_all' : (Gy.biUnion Tuples).card ≤ (Ey y).card ^ K := by
        let φ : (Fin K ↪ Fin 1 ⊕ Fin H1.v ↪ Fin n) → (Fin K → Fin 1 ⊕ Fin H1.v ↪ Fin n) :=
          fun e => (e : Fin K → _)
        have hinj : Set.InjOn φ (Gy.biUnion Tuples) := by
          intro e1 _ e2 _ h; ext i x; exact congrArg Fin.val (congrFun (congrArg DFunLike.coe (congrFun h i)) x)
        have hsub_f : (Gy.biUnion Tuples).image φ ⊆ Fintype.piFinset (fun _ : Fin K => Ey y) := by
          intro g hg
          rcases Finset.mem_image.mp hg with ⟨e, he, rfl⟩
          rcases Finset.mem_biUnion.mp he with ⟨F, hF, hT⟩
          have hFim := (Finset.mem_filter.mp hT).2
          have hFy := (Finset.mem_filter.mp hF).2.2.1
          exact Fintype.mem_piFinset.mpr fun i =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFy (e i) (by rw [← hFim]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
        calc (Gy.biUnion Tuples).card
            = ((Gy.biUnion Tuples).image φ).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Fintype.piFinset (fun _ : Fin K => Ey y)).card := Finset.card_le_card hsub_f
          _ = (Ey y).card ^ K := by simp [Fintype.card_piFinset]
      calc Gy.card * K.factorial
          = ∑ F ∈ Gy, (Tuples F).card := by
            rw [Finset.sum_congr rfl hcard_T, Finset.sum_const, smul_eq_mul]
        _ = (Gy.biUnion Tuples).card := (Finset.card_biUnion hdisj_T).symm
        _ ≤ (Ey y).card ^ K := hcard_all'
        _ ≤ (n ^ H1.v) ^ K := Nat.pow_le_pow_left (hEy_card y) K
    have hsplit_Good : GoodPairs.card = ∑ y : Fin n,
        (Finset.univ.filter (fun F : CopySet => IsGoodSet y F)).card := by
      have heq : GoodPairs = Finset.univ.biUnion (fun y : Fin n =>
          (Finset.univ.filter (fun F : CopySet => IsGoodSet y F)).image (fun F => (y, F))) := by
        ext ⟨y, F⟩; simp [GoodPairs]
      rw [heq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ =>
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro y1 _ y2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨y, F⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
        exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    rw [hsplit_Good, Finset.sum_mul]
    calc ∑ y : Fin n, (Finset.univ.filter (fun F : CopySet => IsGoodSet y F)).card * K.factorial
        ≤ ∑ _y : Fin n, (n ^ H1.v) ^ K := Finset.sum_le_sum fun y _ => hsum_y y
      _ = n * (n ^ H1.v) ^ K := by simp
  have hK_fac : (n : ℝ) ^ 2 ≤ (K.factorial : ℝ) := by
    have hK_ge9 : 9 ≤ K := by omega
    have h4K : 4 ^ K ≤ K.factorial := four_pow_le_factorial hK_ge9
    have hlog : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hn2 : n ^ 2 ≤ 4 ^ K := by
      calc n ^ 2 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_le_pow_left hlog.le 2
        _ = 4 ^ (Nat.log 2 n + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hn2.trans h4K
  have hsum_le : ∑ q ∈ GoodPairs, p ^ (EdgesSet q).card ≤ 1 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfac_pos : (0 : ℝ) < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
    have hpow_eq : p ^ (K * H1.rooted.edgeCount) = ((n : ℝ) ^ (-(H1.v : ℝ))) ^ K := by
      rw [mul_comm, pow_mul, hpe1]
    have hprod_one : ((n : ℝ) ^ H1.v) ^ K * ((n : ℝ) ^ (-(H1.v : ℝ))) ^ K = 1 := by
      rw [← mul_pow, ← Real.rpow_natCast (n : ℝ) H1.v, ← Real.rpow_add hn_pos]
      simp
    have hcard_le : (GoodPairs.card : ℝ) ≤ (n : ℝ) * ((n : ℝ) ^ H1.v) ^ K / (K.factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos]
      exact_mod_cast hcard_Good_mul
    calc
      ∑ q ∈ GoodPairs, p ^ (EdgesSet q).card
          = ∑ _q ∈ GoodPairs, p ^ (K * H1.rooted.edgeCount) :=
            Finset.sum_congr rfl fun q hq => by rw [hcard_Edges q hq]
      _ = (GoodPairs.card : ℝ) * ((n : ℝ) ^ (-(H1.v : ℝ))) ^ K := by rw [hpow_eq]; simp
      _ ≤ (n : ℝ) * ((n : ℝ) ^ H1.v) ^ K / (K.factorial : ℝ) * ((n : ℝ) ^ (-(H1.v : ℝ))) ^ K :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (n : ℝ) / (K.factorial : ℝ) := by
            rw [div_mul_eq_mul_div, mul_assoc, hprod_one, mul_one]
      _ ≤ 1 / (n : ℝ) := by
            rw [div_le_div_iff₀ hfac_pos hn_pos]
            nlinarith only [hK_fac]
  exact le_trans hsub_ev (le_trans (bernoulliProb_exists_finset_le _ hp0 hp1 GoodPairs EdgesSet hEdges_sub) hsum_le)

/-- Deterministic greedy lemma: if y has > M * K copies of H1 rooted at y with distinct special
vertices, then either there exist K pairwise interior-disjoint copies rooted at y, or some
nonempty proper subset A of size j ∈ [1, v1 - 1] is shared by r = 2*b + 1 copies pairwise disjoint
outside A. -/
private def sunflowerBound (r v : ℕ) : ℕ → ℕ
  | 0 => v
  | d + 1 => (r - 1) + (r - 1) * v * sunflowerBound r v d

private lemma greedy_disjoint_or_sunflower {a b n : ℕ} (H1 : GraphH1 a b)
    (G : SimpleGraph (Fin n)) (y : Fin n) (r K : ℕ) (hr : 2 ≤ r)
    (hno_sun : ∀ j : ℕ, 1 ≤ j → j < H1.v →
      ¬∃ (A : Finset (Fin n)) (fs : Fin r → (Fin 1 ⊕ Fin H1.v ↪ Fin n)),
        A.card = j ∧
        (∀ i : Fin r, fs i (.inl 0) = y ∧ IsCopyH1 H1 G (fs i)) ∧
        (∀ i : Fin r, A ⊆ Finset.univ.image (fun u : Fin H1.v => fs i (.inr u))) ∧
        (∀ i1 i2 : Fin r, i1 ≠ i2 →
          ∀ u1 u2 : Fin H1.v, fs i1 (.inr u1) = fs i2 (.inr u2) → fs i1 (.inr u1) ∈ A))
    (hno_disj : ¬∃ fs : Fin K → (Fin 1 ⊕ Fin H1.v ↪ Fin n),
      (∀ i : Fin K, fs i (.inl 0) = y ∧ IsCopyH1 H1 G (fs i)) ∧
      (∀ i1 i2 : Fin K, i1 ≠ i2 → ∀ u1 u2 : Fin H1.v, fs i1 (.inr u1) ≠ fs i2 (.inr u2))) :
    (B1 H1 G y).card ≤ (K - 1) * H1.v * sunflowerBound r H1.v (H1.v - 1) + (K - 1) := by
  classical
  -- For any collection C of copies rooted at y, let Spec(C) = {f(inr special) | f ∈ C}
  let AllC : Finset (Fin 1 ⊕ Fin H1.v ↪ Fin n) :=
    Finset.univ.filter (fun f => f (.inl 0) = y ∧ IsCopyH1 H1 G f)
  let intSet : (Fin 1 ⊕ Fin H1.v ↪ Fin n) → Finset (Fin n) :=
    fun f => Finset.univ.image (fun u : Fin H1.v => f (.inr u))
  have hint_card : ∀ f, (intSet f).card = H1.v := fun f => by
    rw [Finset.card_image_of_injective _ (fun u1 u2 h => Sum.inr.inj (f.injective h)),
        Finset.card_univ, Fintype.card_fin]
  -- Bound the number of distinct special vertices among copies in AllC containing A (|A| = j)
  have hbound_A : ∀ d : ℕ, ∀ A : Finset (Fin n), H1.v - d ≤ A.card → A.card ≤ H1.v → 1 ≤ A.card →
      ((AllC.filter (fun f => A ⊆ intSet f)).image (fun f => f (.inr H1.special))).card ≤
        sunflowerBound r H1.v d := by
    intro d
    induction d with
    | zero =>
      intro A hlo hhi _
      have hcardA : A.card = H1.v := by omega
      have hsub : (AllC.filter (fun f => A ⊆ intSet f)).image (fun f => f (.inr H1.special)) ⊆ A := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
        have hAin := (Finset.mem_filter.mp hf).2
        have heq : A = intSet f := Finset.eq_of_subset_of_card_le hAin (by rw [hint_card, hcardA])
        rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact le_trans (Finset.card_le_card hsub) hcardA.le
    | succ d ih =>
      intro A hlo hhi hApos
      by_cases heq_v : A.card = H1.v
      · have hsub : (AllC.filter (fun f => A ⊆ intSet f)).image (fun f => f (.inr H1.special)) ⊆ A := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
          have hAin := (Finset.mem_filter.mp hf).2
          have heq : A = intSet f := Finset.eq_of_subset_of_card_le hAin (by rw [hint_card, heq_v])
          rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hle_v : H1.v ≤ sunflowerBound r H1.v (d + 1) := by
          clear ih hsub
          induction d + 1 with
          | zero => exact le_rfl
          | succ m ihm =>
            unfold sunflowerBound
            have : 1 ≤ r - 1 := by omega
            calc H1.v ≤ sunflowerBound r H1.v m := ihm
              _ = 1 * 1 * sunflowerBound r H1.v m := by ring
              _ ≤ (r - 1) * H1.v * sunflowerBound r H1.v m :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul this H1.hv_pos)
              _ ≤ _ := Nat.le_add_left _ _
        exact le_trans (Finset.card_le_card hsub) (by rw [heq_v]; exact hle_v)
      · have hA_lt : A.card < H1.v := by omega
        -- Pick a maximal subset M ⊆ AllC.filter (A ⊆ intSet) pairwise disjoint outside A
        let Pool := AllC.filter (fun f => A ⊆ intSet f)
        let IsGoodM : Finset (Fin 1 ⊕ Fin H1.v ↪ Fin n) → Prop := fun M =>
          M ⊆ Pool ∧ ∀ f1 ∈ M, ∀ f2 ∈ M, f1 ≠ f2 → ∀ u1 u2 : Fin H1.v,
            f1 (.inr u1) = f2 (.inr u2) → f1 (.inr u1) ∈ A
        let cands := Pool.powerset.filter IsGoodM
        have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
          Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
        obtain ⟨M, hM_mem, hM_max⟩ := cands.exists_max_image Finset.card hne_c
        have hM_sub : M ⊆ Pool := (Finset.mem_filter.mp hM_mem).2.1
        have hM_disj := (Finset.mem_filter.mp hM_mem).2.2
        have hM_lt : M.card < r := by
          by_contra hge
          push Not at hge
          obtain ⟨M', hM'_sub, hM'_card⟩ := Finset.exists_subset_card_eq hge
          let eM : Fin r ≃ M' := (Fintype.equivFinOfCardEq (by simp [hM'_card])).symm
          apply hno_sun A.card hApos hA_lt
          refine ⟨A, fun i => (eM i).val, rfl, ?_, ?_, ?_⟩
          · intro i
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hM_sub (hM'_sub (eM i).property))).1).2
          · intro i
            exact (Finset.mem_filter.mp (hM_sub (hM'_sub (eM i).property))).2
          · intro i1 i2 hne u1 u2 heq
            exact hM_disj _ (hM'_sub (eM i1).property) _ (hM'_sub (eM i2).property)
              (fun h => hne (eM.injective (Subtype.ext h))) u1 u2 heq
        let W : Finset (Fin n) := (M.biUnion intSet) \ A
        have hW_card : W.card ≤ (r - 1) * H1.v := by
          calc W.card ≤ (M.biUnion intSet).card := Finset.card_le_card Finset.sdiff_subset
            _ ≤ ∑ f ∈ M, (intSet f).card := Finset.card_biUnion_le
            _ = M.card * H1.v := by simp_rw [hint_card]; simp
            _ ≤ (r - 1) * H1.v := Nat.mul_le_mul_right _ (by omega)
        have hcover : Pool.image (fun f => f (.inr H1.special)) ⊆
            (M.image (fun f => f (.inr H1.special))) ∪
            W.biUnion (fun w => (AllC.filter (fun f => insert w A ⊆ intSet f)).image (fun f => f (.inr H1.special))) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨f, hf, rfl⟩
          by_cases hfM : f ∈ M
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hfM)
          · have hhit : ∃ w ∈ W, w ∈ intSet f := by
              by_contra hno
              push Not at hno
              have hgood_ins : insert f M ∈ cands := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset (hM_sub |> fun _ => hf) (hM_sub)),
                  Finset.insert_subset hf hM_sub, ?_⟩
                intro f1 h1 f2 h2 hne u1 u2 heq
                rcases Finset.mem_insert.mp h1 with rfl | h1M
                · rcases Finset.mem_insert.mp h2 with rfl | h2M
                  · exact (hne rfl).elim
                  · by_contra hnotA
                    have hw : f1 (.inr u1) ∈ W := Finset.mem_sdiff.mpr
                      ⟨Finset.mem_biUnion.mpr ⟨f2, h2M, by rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u2)⟩, hnotA⟩
                    exact hno _ hw (Finset.mem_image_of_mem _ (Finset.mem_univ u1))
                · rcases Finset.mem_insert.mp h2 with rfl | h2M
                  · by_contra hnotA
                    have hw : f2 (.inr u2) ∈ W := Finset.mem_sdiff.mpr
                      ⟨Finset.mem_biUnion.mpr ⟨f1, h1M, by rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u1)⟩,
                        by rw [← heq]; exact hnotA⟩
                    exact hno _ hw (Finset.mem_image_of_mem _ (Finset.mem_univ u2))
                  · exact hM_disj f1 h1M f2 h2M hne u1 u2 heq
              have hle := hM_max (insert f M) hgood_ins
              rw [Finset.card_insert_of_notMem hfM] at hle
              omega
            rcases hhit with ⟨w, hwW, hwin⟩
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwW, ?_⟩)
            exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,
              Finset.insert_subset hwin (Finset.mem_filter.mp hf).2⟩, rfl⟩
        calc (Pool.image (fun f => f (.inr H1.special))).card
            ≤ (M.image (fun f => f (.inr H1.special))).card +
              ∑ w ∈ W, ((AllC.filter (fun f => insert w A ⊆ intSet f)).image (fun f => f (.inr H1.special))).card :=
              le_trans (Finset.card_le_card hcover)
                (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
          _ ≤ M.card + ∑ _w ∈ W, sunflowerBound r H1.v d := by
              refine Nat.add_le_add Finset.card_image_le (Finset.sum_le_sum fun w hw => ?_)
              have hwnot : w ∉ A := (Finset.mem_sdiff.mp hw).2
              have hc : (insert w A).card = A.card + 1 := Finset.card_insert_of_notMem hwnot
              exact ih (insert w A) (by omega) (by omega) (by omega)
          _ = M.card + W.card * sunflowerBound r H1.v d := by simp
          _ ≤ (r - 1) + (r - 1) * H1.v * sunflowerBound r H1.v d :=
              Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hW_card)
  -- Pick a maximal pairwise interior-disjoint collection M0 ⊆ AllC
  let IsDisjM : Finset (Fin 1 ⊕ Fin H1.v ↪ Fin n) → Prop := fun M =>
    M ⊆ AllC ∧ ∀ f1 ∈ M, ∀ f2 ∈ M, f1 ≠ f2 → ∀ u1 u2 : Fin H1.v, f1 (.inr u1) ≠ f2 (.inr u2)
  let cands0 := AllC.powerset.filter IsDisjM
  have hne0 : cands0.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
  obtain ⟨M0, hM0_mem, hM0_max⟩ := cands0.exists_max_image Finset.card hne0
  have hM0_sub : M0 ⊆ AllC := (Finset.mem_filter.mp hM0_mem).2.1
  have hM0_disj := (Finset.mem_filter.mp hM0_mem).2.2
  have hM0_lt : M0.card < K := by
    by_contra hge
    push Not at hge
    obtain ⟨M', hM'_sub, hM'_card⟩ := Finset.exists_subset_card_eq hge
    let eM : Fin K ≃ M' := (Fintype.equivFinOfCardEq (by simp [hM'_card])).symm
    apply hno_disj
    refine ⟨fun i => (eM i).val, ?_, ?_⟩
    · intro i; exact (Finset.mem_filter.mp (hM0_sub (hM'_sub (eM i).property))).2
    · intro i1 i2 hne u1 u2
      exact hM0_disj _ (hM'_sub (eM i1).property) _ (hM'_sub (eM i2).property)
        (fun h => hne (eM.injective (Subtype.ext h))) u1 u2
  let W0 : Finset (Fin n) := M0.biUnion intSet
  have hW0_card : W0.card ≤ (K - 1) * H1.v := by
    calc W0.card ≤ ∑ f ∈ M0, (intSet f).card := Finset.card_biUnion_le
      _ = M0.card * H1.v := by simp_rw [hint_card]; simp
      _ ≤ (K - 1) * H1.v := Nat.mul_le_mul_right _ (by omega)
  have hcover0 : B1 H1 G y ⊆ (M0.image (fun f => f (.inr H1.special))) ∪
      W0.biUnion (fun w => (AllC.filter (fun f => {w} ⊆ intSet f)).image (fun f => f (.inr H1.special))) := by
    intro v hv
    rcases (mem_B1 H1 G y v).mp hv with ⟨f, hcopy, hy, hsp⟩
    have hf_mem : f ∈ AllC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hcopy⟩
    by_cases hfM : f ∈ M0
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f, hfM, hsp⟩)
    · have hhit : ∃ w ∈ W0, w ∈ intSet f := by
        by_contra hno
        push Not at hno
        have hgood_ins : insert f M0 ∈ cands0 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hf_mem hM0_sub),
            Finset.insert_subset hf_mem hM0_sub, ?_⟩
          intro f1 h1 f2 h2 hne u1 u2 heq
          rcases Finset.mem_insert.mp h1 with rfl | h1M
          · rcases Finset.mem_insert.mp h2 with rfl | h2M
            · exact (hne rfl).elim
            · exact hno _ (Finset.mem_biUnion.mpr ⟨f2, h2M, by rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u2)⟩)
                (Finset.mem_image_of_mem _ (Finset.mem_univ u1))
          · rcases Finset.mem_insert.mp h2 with rfl | h2M
            · exact hno _ (Finset.mem_biUnion.mpr ⟨f1, h1M, by rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u1)⟩)
                (Finset.mem_image_of_mem _ (Finset.mem_univ u2))
            · exact hM0_disj f1 h1M f2 h2M hne u1 u2 heq
        have hle := hM0_max (insert f M0) hgood_ins
        rw [Finset.card_insert_of_notMem hfM] at hle
        omega
      rcases hhit with ⟨w, hwW, hwin⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwW, ?_⟩)
      exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf_mem, Finset.singleton_subset_iff.mpr hwin⟩, hsp⟩
  calc (B1 H1 G y).card
      ≤ (M0.image (fun f => f (.inr H1.special))).card +
        ∑ w ∈ W0, ((AllC.filter (fun f => {w} ⊆ intSet f)).image (fun f => f (.inr H1.special))).card :=
        le_trans (Finset.card_le_card hcover0)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
    _ ≤ M0.card + ∑ _w ∈ W0, sunflowerBound r H1.v (H1.v - 1) := by
        refine Nat.add_le_add Finset.card_image_le (Finset.sum_le_sum fun w _ => ?_)
        exact hbound_A (H1.v - 1) {w} (by simp; omega) (by simp; exact H1.hv_pos) (by simp)
    _ = M0.card + W0.card * sunflowerBound r H1.v (H1.v - 1) := by simp
    _ ≤ (K - 1) + (K - 1) * H1.v * sunflowerBound r H1.v (H1.v - 1) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hW0_card)
    _ = (K - 1) * H1.v * sunflowerBound r H1.v (H1.v - 1) + (K - 1) := by omega

/-- Event E1: max_y |B1(y)| ≤ C1 * (Nat.log 2 n + 10) holds with failure probability ≤ 1 / 12
for all sufficiently large n. -/
private lemma prob_max_B1_bound {a b : ℕ} (H1 : GraphH1 a b) (ha : 1 ≤ a) (hab : a < b) :
    ∃ (C1 N1 : ℕ), 1 ≤ C1 ∧ ∀ n : ℕ, N1 ≤ n →
      let p : ℝ := (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))
      bernoulliProb (offDiagPairs n) p
        (fun S => ∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 H1 (mkGraph S) y).card) ≤ 1 / 12 := by
  classical
  let r : ℕ := 2 * b + 1
  let M : ℕ := H1.v * sunflowerBound r H1.v (H1.v - 1) + 1
  let Ctot : ℝ := 1 + ∑ j ∈ Finset.Ico 1 H1.v,
    (2 : ℝ) ^ H1.v * ((2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ)) ^ (r - 1)
  refine ⟨M, Nat.ceil (12 * Ctot) + 2, by omega, fun n hn => ?_⟩
  intro p
  have hn1 : 1 ≤ n := by omega
  have hb : 1 ≤ b := by omega
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hp1 : p ≤ 1 := rpow_neg_div_le_one ha hb hn1
  let K : ℕ := Nat.log 2 n + 10
  let SunEvent : ℕ → Finset (Sym2 (Fin n)) → Prop := fun j S =>
    ∃ (y : Fin n) (A : Finset (Fin n)) (fs : Fin r → (Fin 1 ⊕ Fin H1.v ↪ Fin n)),
      A.card = j ∧
      (∀ i : Fin r, fs i (.inl 0) = y ∧ rootedCopyEdges H1.rooted (fs i) ⊆ S) ∧
      (∀ i : Fin r, A ⊆ Finset.univ.image (fun u : Fin H1.v => fs i (.inr u))) ∧
      (∀ i1 i2 : Fin r, i1 ≠ i2 →
        ∀ u1 u2 : Fin H1.v, fs i1 (.inr u1) = fs i2 (.inr u2) → fs i1 (.inr u1) ∈ A)
  let DisjEvent : Finset (Sym2 (Fin n)) → Prop := fun S =>
    ∃ (y : Fin n) (fs : Fin K → (Fin 1 ⊕ Fin H1.v ↪ Fin n)),
      (∀ i : Fin K, fs i (.inl 0) = y ∧ rootedCopyEdges H1.rooted (fs i) ⊆ S) ∧
      (∀ i1 i2 : Fin K, i1 ≠ i2 → ∀ u1 u2 : Fin H1.v, fs i1 (.inr u1) ≠ fs i2 (.inr u2))
  have hmono : bernoulliProb (offDiagPairs n) p
      (fun S => ∃ y : Fin n, M * K < (B1 H1 (mkGraph S) y).card) ≤
      bernoulliProb (offDiagPairs n) p (fun S => DisjEvent S ∨ ∃ j ∈ Finset.Ico 1 H1.v, SunEvent j S) := by
    refine bernoulliProb_mono _ hp0 hp1 fun S _ => ?_
    rintro ⟨y, hgt⟩
    by_contra hnone
    push Not at hnone
    have hno_disj : ¬∃ fs : Fin K → (Fin 1 ⊕ Fin H1.v ↪ Fin n),
        (∀ i : Fin K, fs i (.inl 0) = y ∧ IsCopyH1 H1 (mkGraph S) (fs i)) ∧
        (∀ i1 i2 : Fin K, i1 ≠ i2 → ∀ u1 u2 : Fin H1.v, fs i1 (.inr u1) ≠ fs i2 (.inr u2)) := by
      rintro ⟨fs, hfs, hdisj⟩
      apply hnone.1
      exact ⟨y, fs, fun i => ⟨(hfs i).1, (isRootedCopy_mkGraph_iff H1.rooted S (fs i)).mp (hfs i).2⟩, hdisj⟩
    have hno_sun : ∀ j : ℕ, 1 ≤ j → j < H1.v →
        ¬∃ (A : Finset (Fin n)) (fs : Fin r → (Fin 1 ⊕ Fin H1.v ↪ Fin n)),
          A.card = j ∧
          (∀ i : Fin r, fs i (.inl 0) = y ∧ IsCopyH1 H1 (mkGraph S) (fs i)) ∧
          (∀ i : Fin r, A ⊆ Finset.univ.image (fun u : Fin H1.v => fs i (.inr u))) ∧
          (∀ i1 i2 : Fin r, i1 ≠ i2 →
            ∀ u1 u2 : Fin H1.v, fs i1 (.inr u1) = fs i2 (.inr u2) → fs i1 (.inr u1) ∈ A) := by
      intro j hj1 hj2
      rintro ⟨A, fs, hAc, hfs, hAsub, hdisj⟩
      apply hnone.2 j (Finset.mem_Ico.mpr ⟨hj1, hj2⟩)
      exact ⟨y, A, fs, hAc, fun i => ⟨(hfs i).1, (isRootedCopy_mkGraph_iff H1.rooted S (fs i)).mp (hfs i).2⟩, hAsub, hdisj⟩
    have hle := greedy_disjoint_or_sunflower H1 (mkGraph S) y r K (by omega) hno_sun hno_disj
    have hle_MK : (K - 1) * H1.v * sunflowerBound r H1.v (H1.v - 1) + (K - 1) ≤ M * K := by
      have : (K - 1) * H1.v * sunflowerBound r H1.v (H1.v - 1) + (K - 1) = M * (K - 1) := by
        simp only [M]; ring
      rw [this]; exact Nat.mul_le_mul_left M (Nat.sub_le K 1)
    omega
  have hbound : bernoulliProb (offDiagPairs n) p
      (fun S => DisjEvent S ∨ ∃ j ∈ Finset.Ico 1 H1.v, SunEvent j S) ≤ Ctot / (n : ℝ) := by
    calc
      bernoulliProb (offDiagPairs n) p (fun S => DisjEvent S ∨ ∃ j ∈ Finset.Ico 1 H1.v, SunEvent j S)
          ≤ bernoulliProb (offDiagPairs n) p DisjEvent +
            bernoulliProb (offDiagPairs n) p (fun S => ∃ j ∈ Finset.Ico 1 H1.v, SunEvent j S) :=
            bernoulliProb_or_le _ hp0 hp1 _ _
      _ ≤ 1 / (n : ℝ) + ∑ j ∈ Finset.Ico 1 H1.v, bernoulliProb (offDiagPairs n) p (SunEvent j) :=
            add_le_add (prob_H1_disjoint_le H1 ha hab hn1) (bernoulliProb_exists_le _ hp0 hp1 _ _)
      _ ≤ 1 / (n : ℝ) + ∑ j ∈ Finset.Ico 1 H1.v,
            ((2 : ℝ) ^ H1.v * ((2 : ℝ) ^ H1.v * (H1.v.factorial : ℝ)) ^ (r - 1)) / (n : ℝ) := by
            gcongr with j hj
            have hj' := Finset.mem_Ico.mp hj
            exact prob_H1_sunflower_le H1 ha hab hn1 j hj'.1 hj'.2
      _ = Ctot / (n : ℝ) := by
            simp only [Ctot, add_div, Finset.sum_div]
  have hfinal : Ctot / (n : ℝ) ≤ 1 / 12 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h12C : 12 * Ctot ≤ (n : ℝ) := by
      have h1 : 12 * Ctot ≤ (Nat.ceil (12 * Ctot) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (12 * Ctot) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil (12 * Ctot) ≤ n by omega)
      exact h1.trans h2
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 12)]
    linarith
  exact le_trans hmono (le_trans hbound hfinal)


private theorem solve_H2 : OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H2 := by
  classical
  intro a b ha hab v1 G1 sp hv1 hno hbal hstr
  let rg1 : RootedGraph 1 v1 := ⟨G1, Classical.decRel G1.Adj, hno⟩
  have hsub1 : ∀ T : Finset (Fin v1), rg1.subEdgeCount T =
      (G1.edgeFinset.filter fun e => ∀ x ∈ e, x.elim (fun _ => True) (· ∈ T)).card := fun T => by
    dsimp only [RootedGraph.subEdgeCount, rg1]
    refine congrArg Finset.card (Finset.ext fun e => ?_)
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨he, hall⟩; refine ⟨he, fun x hx => ?_⟩; cases x with | inl _ => trivial | inr u => exact hall (.inr u) hx
    · rintro ⟨he, hall⟩; refine ⟨he, fun x hx => ?_⟩; cases x with | inl _ => trivial | inr u => exact hall (.inr u) hx
  let gH1 : GraphH1 a b := {
    v := v1
    hv_pos := hv1
    rooted := rg1
    special := sp
    balanced_eq := hbal
    strict_balance := fun T hT hTu => by rw [hsub1 T]; exact hstr T hT hTu
  }
  obtain ⟨C1, N1, hC1, hbound⟩ := prob_max_B1_bound gH1 (by omega : 1 ≤ a) hab
  refine ⟨C1, N1, hC1, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (ha.trans hab))
  have hsub_srg :
      {G : SimpleGraph (Fin n) | ∃ y : Fin n, C1 * (Nat.log 2 n + 10) <
        (Finset.univ.filter fun v => ∃ f : Fin 1 ⊕ Fin v1 ↪ Fin n, (∀ u w, G1.Adj u w → G.Adj (f u) (f w)) ∧ f (.inl 0) = y ∧ f (.inr sp) = v).card} ⊆
      {G : SimpleGraph (Fin n) | ∃ y : Fin n, C1 * (Nat.log 2 n + 10) < (B1 gH1 G y).card} := by
    intro G ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have hcard_eq : (B1 gH1 G y).card =
        (Finset.univ.filter fun v => ∃ f : Fin 1 ⊕ Fin v1 ↪ Fin n,
          (∀ u w, G1.Adj u w → G.Adj (f u) (f w)) ∧ f (.inl 0) = y ∧ f (.inr sp) = v).card :=
      congrArg Finset.card (Finset.ext fun v => by
        simp only [mem_B1, R1, IsCopyH1, IsRootedCopy, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
    rwa [hcard_eq]
  refine le_trans (MeasureTheory.measure_mono hsub_srg) ?_
  rw [sparseRandomGraph_eq_bernoulliProb n ((a : ℝ) / (b : ℝ)) hpos]
  have hneg : -((a : ℝ) / (b : ℝ)) = -(a : ℝ) / (b : ℝ) := by ring
  rw [hneg]
  exact ENNReal.ofReal_le_ofReal (hbound n hn)

end ShelahSpencerStepH2

theorem OMA.solution : OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H2 :=
  ShelahSpencerStepH2.solve_H2
