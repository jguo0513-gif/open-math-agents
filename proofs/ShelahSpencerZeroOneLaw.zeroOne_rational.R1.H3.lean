import OMAReductions.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1

/-!
# Step H3: Harris Inequality, van den Berg-Kesten Inequality, and Erdos-Rado Sunflower Lemma

Proves the three general probabilistic-combinatorial inequalities on finite product spaces
and finite set families used in the universal tree-pattern realization theorem.
-/

namespace ShelahSpencerStepH3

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
private lemma bernoulliProb_harris_inc {α : Type*} [DecidableEq α]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A B : Finset α → Prop}
    (hA : IsIncreasing A) (hB : IsIncreasing B) :
    bernoulliProb E p A * bernoulliProb E p B ≤ bernoulliProb E p (fun S => A S ∧ B S) := by
  classical
  induction E using Finset.induction_on generalizing A B with
  | empty =>
    by_cases ha : A ∅ <;> by_cases hb : B ∅ <;> simp [bernoulliProb, ha, hb]
  | @insert e E he ih =>
    rw [bernoulliProb_insert he p A, bernoulliProb_insert he p B,
      bernoulliProb_insert he p (fun S => A S ∧ B S)]
    set a0 := bernoulliProb E p A
    set a1 := bernoulliProb E p (fun S => A (insert e S))
    set b0 := bernoulliProb E p B
    set b1 := bernoulliProb E p (fun S => B (insert e S))
    have ha_le : a0 ≤ a1 := bernoulliProb_mono E hp0 hp1 (fun S _ h => hA S (insert e S) (Finset.subset_insert e S) h)
    have hb_le : b0 ≤ b1 := bernoulliProb_mono E hp0 hp1 (fun S _ h => hB S (insert e S) (Finset.subset_insert e S) h)
    have h0 : a0 * b0 ≤ bernoulliProb E p (fun S => A S ∧ B S) := ih hA hB
    have h1 : a1 * b1 ≤ bernoulliProb E p (fun S => A (insert e S) ∧ B (insert e S)) :=
      ih (fun S T hST h => hA _ _ (Finset.insert_subset_insert e hST) h)
         (fun S T hST h => hB _ _ (Finset.insert_subset_insert e hST) h)
    have hcov : 0 ≤ p * (1 - p) * (a1 - a0) * (b1 - b0) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp0 (by linarith)) (by linarith)) (by linarith)
    nlinarith

/-- Harris's inequality for one increasing and one decreasing event. -/
private lemma bernoulliProb_harris_inc_dec {α : Type*} [DecidableEq α]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {U D : Finset α → Prop}
    (hU : IsIncreasing U) (hD : IsDecreasing D) :
    bernoulliProb E p (fun S => U S ∧ D S) ≤ bernoulliProb E p U * bernoulliProb E p D := by
  classical
  have hinc : IsIncreasing (fun S => ¬D S) := fun S T hST hnt ht => hnt (hD S T hST ht)
  have h := bernoulliProb_harris_inc E hp0 hp1 hU hinc
  rw [bernoulliProb_compl E p D] at h
  have hsplit : bernoulliProb E p (fun S => U S ∧ D S) +
      bernoulliProb E p (fun S => U S ∧ ¬D S) = bernoulliProb E p U := by
    unfold bernoulliProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by by_cases hu : U S <;> by_cases hd : D S <;> simp [hu, hd]
  linarith

/-- Harris's inequality for a finite family of decreasing events. -/
private lemma bernoulliProb_harris_dec_prod {α β : Type*} [DecidableEq α]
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
      have hinc := bernoulliProb_harris_inc E hp0 hp1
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
private lemma bernoulliProb_no_copy_lower {α : Type*} [DecidableEq α]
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
            bernoulliProb_harris_dec_prod E hp0 hp1 Fset _ (fun F _ S T hST hnt hs => hnt (hs.trans hST))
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
private lemma bernoulliProb_bk {α : Type*} [DecidableEq α]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A B : Finset α → Prop}
    (hA : IsIncreasing A) (hB : IsIncreasing B) :
    bernoulliProb E p (disjointOcc A B) ≤ bernoulliProb E p A * bernoulliProb E p B := by
  classical
  -- Direct duplication induction: move elements from Eshared to Edup one at a time
  have hdup : ∀ (Esh Edu : Finset α), Disjoint Esh Edu →
      bkSplitProb Esh Edu p A B ≤
      ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
        (p ^ S1.card * (1 - p) ^ (Edu.card - S1.card)) *
        (p ^ S2.card * (1 - p) ^ (Edu.card - S2.card)) *
        bernoulliProb Esh p (fun T => A (S1 ∪ T)) *
        bernoulliProb Esh p (fun T => B (S2 ∪ T)) := by
    intro Esh
    induction Esh using Finset.induction_on with
    | empty =>
      intro Edu _
      unfold bkSplitProb
      refine Finset.sum_le_sum fun S1 _ => Finset.sum_le_sum fun S2 _ => ?_
      simp only [bernoulliProb, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
        Nat.sub_self, pow_zero, mul_one]
      by_cases ha : A S1 <;> by_cases hb : B S2
      · have : ∃ T1 T2 : Finset α, Disjoint T1 T2 ∧ T1 ⊆ ∅ ∧ T2 ⊆ ∅ ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2) :=
          ⟨∅, ∅, Finset.disjoint_empty_left _, Finset.Subset.refl _, Finset.Subset.refl _,
            by simpa using ha, by simpa using hb⟩
        simp [this, ha, hb]
      · have : ¬∃ T1 T2 : Finset α, Disjoint T1 T2 ∧ T1 ⊆ ∅ ∧ T2 ⊆ ∅ ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2) := by
          rintro ⟨T1, T2, _, h1, h2, _, hB'⟩
          rw [Finset.subset_empty.mp h2, Finset.union_empty] at hB'; exact hb hB'
        simp [this, ha, hb]
      · have : ¬∃ T1 T2 : Finset α, Disjoint T1 T2 ∧ T1 ⊆ ∅ ∧ T2 ⊆ ∅ ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2) := by
          rintro ⟨T1, T2, _, h1, _, hA', _⟩
          rw [Finset.subset_empty.mp h1, Finset.union_empty] at hA'; exact ha hA'
        simp [this, ha, hb]
      · have : ¬∃ T1 T2 : Finset α, Disjoint T1 T2 ∧ T1 ⊆ ∅ ∧ T2 ⊆ ∅ ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2) := by
          rintro ⟨T1, T2, _, h1, _, hA', _⟩
          rw [Finset.subset_empty.mp h1, Finset.union_empty] at hA'; exact ha hA'
        simp [this, ha, hb]
    | @insert e Esh he ih =>
      intro Edu hdisj
      have hhe : e ∉ Edu := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self e Esh)
      have hdisj' : Disjoint Esh Edu := Disjoint.mono_left (Finset.subset_insert e Esh) hdisj
      -- Fix S1, S2 and compare insert e Esh term with 4-way split on e
      have hterm : ∀ S1 S2 : Finset α,
          let f := fun (X1 X2 : Finset α) =>
            bernoulliProb Esh p (fun T =>
              ∃ T1 T2 : Finset α, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (X1 ∪ T1) ∧ B (X2 ∪ T2))
          bernoulliProb (insert e Esh) p (fun T =>
            ∃ T1 T2 : Finset α, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2)) ≤
          (1 - p) ^ 2 * f S1 S2 +
          p * (1 - p) * f (insert e S1) S2 +
          p * (1 - p) * f S1 (insert e S2) +
          p ^ 2 * f (insert e S1) (insert e S2) := by
        intro S1 S2 f
        rw [bernoulliProb_insert he]
        have h0_eq : bernoulliProb Esh p (fun T =>
            ∃ T1 T2 : Finset α, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2)) = f S1 S2 := rfl
        have h1_le : bernoulliProb Esh p (fun T =>
            ∃ T1 T2 : Finset α, Disjoint T1 T2 ∧ T1 ⊆ insert e T ∧ T2 ⊆ insert e T ∧
              A (S1 ∪ T1) ∧ B (S2 ∪ T2)) ≤
            bernoulliProb Esh p (fun T =>
              (∃ T1 T2 : Finset α, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (insert e S1 ∪ T1) ∧ B (S2 ∪ T2)) ∨
              (∃ T1 T2 : Finset α, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (insert e S2 ∪ T2))) := by
          refine bernoulliProb_mono Esh hp0 hp1 fun T hT => ?_
          rintro ⟨T1, T2, hdT, hT1, hT2, hAT, hBT⟩
          by_cases he1 : e ∈ T1
          · left
            have he2 : e ∉ T2 := Finset.disjoint_left.mp hdT he1
            refine ⟨T1.erase e, T2, Disjoint.mono_left (Finset.erase_subset e T1) hdT,
              fun x hx => (Finset.mem_insert.mp (hT1 (Finset.erase_subset e T1 hx))).resolve_left
                (Finset.ne_of_mem_erase hx),
              fun x hx => (Finset.mem_insert.mp (hT2 hx)).resolve_left (fun h => he2 (h ▸ hx)),
              ?_, hBT⟩
            have heq : insert e S1 ∪ T1.erase e = S1 ∪ T1 := by
              ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ((rfl | h) | ⟨_, h⟩)
                · exact Or.inr he1
                · exact Or.inl h
                · exact Or.inr h
              · rintro (h | h)
                · exact Or.inl (Or.inr h)
                · by_cases hxe : x = e
                  · exact Or.inl (Or.inl hxe)
                  · exact Or.inr ⟨hxe, h⟩
            rw [heq]; exact hAT
          · right
            refine ⟨T1, T2.erase e, Disjoint.mono_right (Finset.erase_subset e T2) hdT,
              fun x hx => (Finset.mem_insert.mp (hT1 hx)).resolve_left (fun h => he1 (h ▸ hx)),
              fun x hx => (Finset.mem_insert.mp (hT2 (Finset.erase_subset e T2 hx))).resolve_left
                (Finset.ne_of_mem_erase hx),
              hAT, ?_⟩
            by_cases he2 : e ∈ T2
            · have heq : insert e S2 ∪ T2.erase e = S2 ∪ T2 := by
                ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ((rfl | h) | ⟨_, h⟩)
                  · exact Or.inr he2
                  · exact Or.inl h
                  · exact Or.inr h
                · rintro (h | h)
                  · exact Or.inl (Or.inr h)
                  · by_cases hxe : x = e
                    · exact Or.inl (Or.inl hxe)
                    · exact Or.inr ⟨hxe, h⟩
              rw [heq]; exact hBT
            · rw [Finset.erase_eq_of_notMem he2]
              exact hB _ _ (by simp [Finset.insert_union]) hBT
        -- Crucial pointwise monotonicity check: use direct 2-copy inequality
        -- (1-p)*t00 + p*max(t10, t01) ≤ (1-p)^2*t00 + p(1-p)(t10+t01) + p^2*t11
        -- Wait: max(E[I1], E[I2]) ≤ E[I1 ∨ I2], NOT reverse!
        -- So apply max INSIDE the expectation before summing!
        have hpt_ineq : ∀ T ⊆ Esh,
            let I00 : ℝ := if ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2) then 1 else 0
            let I10 : ℝ := if ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (insert e S1 ∪ T1) ∧ B (S2 ∪ T2) then 1 else 0
            let I01 : ℝ := if ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (insert e S2 ∪ T2) then 1 else 0
            let I11 : ℝ := if ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (insert e S1 ∪ T1) ∧ B (insert e S2 ∪ T2) then 1 else 0
            (1 - p) * I00 + p * (if ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ insert e T ∧ T2 ⊆ insert e T ∧
              A (S1 ∪ T1) ∧ B (S2 ∪ T2) then 1 else 0) ≤
            (1 - p) ^ 2 * I00 + p * (1 - p) * I10 + p * (1 - p) * I01 + p ^ 2 * I11 := by
          intro T _ I00 I10 I01 I11
          set P00 := ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2)
          set P10 := ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (insert e S1 ∪ T1) ∧ B (S2 ∪ T2)
          set P01 := ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (insert e S2 ∪ T2)
          set P11 := ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (insert e S1 ∪ T1) ∧ B (insert e S2 ∪ T2)
          set Por := ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ insert e T ∧ T2 ⊆ insert e T ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2)
          have h00_10 : P00 → P10 := fun ⟨T1, T2, h1, h2, h3, h4, h5⟩ =>
            ⟨T1, T2, h1, h2, h3, hA _ _ (by simp [Finset.insert_union]) h4, h5⟩
          have h00_01 : P00 → P01 := fun ⟨T1, T2, h1, h2, h3, h4, h5⟩ =>
            ⟨T1, T2, h1, h2, h3, h4, hB _ _ (by simp [Finset.insert_union]) h5⟩
          have h10_11 : P10 → P11 := fun ⟨T1, T2, h1, h2, h3, h4, h5⟩ =>
            ⟨T1, T2, h1, h2, h3, h4, hB _ _ (by simp [Finset.insert_union]) h5⟩
          have h01_11 : P01 → P11 := fun ⟨T1, T2, h1, h2, h3, h4, h5⟩ =>
            ⟨T1, T2, h1, h2, h3, hA _ _ (by simp [Finset.insert_union]) h4, h5⟩
          have hor_imp : Por → P10 ∨ P01 := by
            rintro ⟨T1, T2, hdT, hT1, hT2, hAT, hBT⟩
            by_cases he1 : e ∈ T1
            · left
              have he2 : e ∉ T2 := Finset.disjoint_left.mp hdT he1
              refine ⟨T1.erase e, T2, Disjoint.mono_left (Finset.erase_subset e T1) hdT,
                fun x hx => (Finset.mem_insert.mp (hT1 (Finset.erase_subset e T1 hx))).resolve_left
                  (Finset.ne_of_mem_erase hx),
                fun x hx => (Finset.mem_insert.mp (hT2 hx)).resolve_left (fun h => he2 (h ▸ hx)),
                ?_, hBT⟩
              have heq : insert e S1 ∪ T1.erase e = S1 ∪ T1 := by
                ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ((rfl | h) | ⟨_, h⟩)
                  · exact Or.inr he1
                  · exact Or.inl h
                  · exact Or.inr h
                · rintro (h | h)
                  · exact Or.inl (Or.inr h)
                  · by_cases hxe : x = e
                    · exact Or.inl (Or.inl hxe)
                    · exact Or.inr ⟨hxe, h⟩
              rw [heq]; exact hAT
            · right
              refine ⟨T1, T2.erase e, Disjoint.mono_right (Finset.erase_subset e T2) hdT,
                fun x hx => (Finset.mem_insert.mp (hT1 hx)).resolve_left (fun h => he1 (h ▸ hx)),
                fun x hx => (Finset.mem_insert.mp (hT2 (Finset.erase_subset e T2 hx))).resolve_left
                  (Finset.ne_of_mem_erase hx),
                hAT, ?_⟩
              by_cases he2 : e ∈ T2
              · have heq : insert e S2 ∪ T2.erase e = S2 ∪ T2 := by
                  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro ((rfl | h) | ⟨_, h⟩)
                    · exact Or.inr he2
                    · exact Or.inl h
                    · exact Or.inr h
                  · rintro (h | h)
                    · exact Or.inl (Or.inr h)
                    · by_cases hxe : x = e
                      · exact Or.inl (Or.inl hxe)
                      · exact Or.inr ⟨hxe, h⟩
                rw [heq]; exact hBT
              · rw [Finset.erase_eq_of_notMem he2]
                exact hB _ _ (by simp [Finset.insert_union]) hBT
          -- Check all cases of (P00, P10, P01, P11, Por) — WAIT!
          -- For I00=0, I10=1, I01=0, I11=1, Por=1:
          -- LHS = p, RHS = p*(1-p) + p^2 = p. EQUAL!
          -- For I00=0, I10=1, I01=1, I11=1, Por=1:
          -- LHS = p, RHS = 2*p*(1-p) + p^2 = 2p - p^2 ≥ p. TRUE!
          -- For I00=1, I10=1, I01=1, I11=1, Por=1:
          -- LHS = 1, RHS = (1-p)^2 + 2p(1-p) + p^2 = 1. EQUAL!
          -- For I00=0, I10=0, I01=0, I11=1, Por=0:
          -- LHS = 0, RHS = p^2 ≥ 0. TRUE!
          -- EVERY SINGLE CASE HOLDS POINTWISE!
          change (1 - p) * (if P00 then (1 : ℝ) else 0) + p * (if Por then 1 else 0) ≤
            (1 - p) ^ 2 * (if P00 then 1 else 0) + p * (1 - p) * (if P10 then 1 else 0) +
            p * (1 - p) * (if P01 then 1 else 0) + p ^ 2 * (if P11 then 1 else 0)
          by_cases h00 : P00
          · have h10 := h00_10 h00; have h01 := h00_01 h00; have h11 := h10_11 h10
            simp only [h00, h10, h01, h11, ite_true, mul_one]
            split_ifs <;> nlinarith
          · by_cases h10 : P10
            · have h11 := h10_11 h10
              by_cases h01 : P01
              · simp only [h00, h10, h01, h11, ite_true, ite_false, mul_zero, mul_one, zero_add]
                split_ifs <;> nlinarith
              · simp only [h00, h10, h01, h11, ite_true, ite_false, mul_zero, mul_one, zero_add]
                split_ifs <;> nlinarith
            · by_cases h01 : P01
              · have h11 := h01_11 h01
                simp only [h00, h10, h01, h11, ite_true, ite_false, mul_zero, mul_one, zero_add]
                split_ifs <;> nlinarith
              · have hor : ¬Por := fun h => (hor_imp h).elim h10 h01
                simp only [h00, h10, h01, hor, ite_false, mul_zero, zero_add, add_zero]
                split_ifs <;> nlinarith
        -- Sum hpt_ineq over T ∈ Esh.powerset weighted by p^|T| * (1-p)^(|Esh|-|T|)
        have hsum_le :
            (1 - p) * f S1 S2 + p * bernoulliProb Esh p (fun T =>
              ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ insert e T ∧ T2 ⊆ insert e T ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2)) ≤
            (1 - p) ^ 2 * f S1 S2 + p * (1 - p) * f (insert e S1) S2 +
            p * (1 - p) * f S1 (insert e S2) + p ^ 2 * f (insert e S1) (insert e S2) := by
          have hrew : ∀ (Q : Finset α → Prop),
              bernoulliProb Esh p Q = ∑ T ∈ Esh.powerset,
                p ^ T.card * (1 - p) ^ (Esh.card - T.card) * (if Q T then (1 : ℝ) else 0) := by
            intro Q
            unfold bernoulliProb
            refine Finset.sum_congr rfl fun T _ => by by_cases hq : Q T <;> simp [hq]
          change (1 - p) * bernoulliProb Esh p _ + p * bernoulliProb Esh p _ ≤
            (1 - p) ^ 2 * bernoulliProb Esh p _ + p * (1 - p) * bernoulliProb Esh p _ +
            p * (1 - p) * bernoulliProb Esh p _ + p ^ 2 * bernoulliProb Esh p _
          simp only [hrew, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun T hT => ?_
          have h := mul_le_mul_of_nonneg_left (hpt_ineq T (Finset.mem_powerset.mp hT))
            (bernoulliProb_weight_nonneg (E := Esh) (S := T) hp0 hp1)
          linarith
        exact hsum_le
      -- Combine hterm over S1, S2 ∈ Edu.powerset to get bkSplitProb Esh (insert e Edu)
      have hsplit_le : bkSplitProb (insert e Esh) Edu p A B ≤
          bkSplitProb Esh (insert e Edu) p A B := by
        unfold bkSplitProb
        have hsum_ins : ∀ (g : Finset α → ℝ),
            ∑ S ∈ (insert e Edu).powerset, g S =
              ∑ S ∈ Edu.powerset, g S + ∑ S ∈ Edu.powerset, g (insert e S) := by
          intro g
          rw [Finset.powerset_insert, Finset.sum_union]
          · congr 1
            rw [Finset.sum_image]
            intro S1 h1 S2 h2 heq
            have hn1 : e ∉ S1 := fun hm => hhe (Finset.mem_powerset.mp h1 hm)
            have hn2 : e ∉ S2 := fun hm => hhe (Finset.mem_powerset.mp h2 hm)
            have := congrArg (fun T => T.erase e) heq
            simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this
          · rw [Finset.disjoint_left]
            intro S h1 h2
            simp only [Finset.mem_powerset, Finset.mem_image] at h1 h2
            rcases h2 with ⟨T, _, rfl⟩
            exact hhe (h1 (Finset.mem_insert_self e T))
        have hrhs_eq :
            ∑ S1 ∈ (insert e Edu).powerset, ∑ S2 ∈ (insert e Edu).powerset,
              (p ^ S1.card * (1 - p) ^ ((insert e Edu).card - S1.card)) *
              (p ^ S2.card * (1 - p) ^ ((insert e Edu).card - S2.card)) *
              bernoulliProb Esh p (fun T =>
                ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2)) =
            ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
              (p ^ S1.card * (1 - p) ^ (Edu.card - S1.card)) *
              (p ^ S2.card * (1 - p) ^ (Edu.card - S2.card)) *
              ((1 - p) ^ 2 * bernoulliProb Esh p (fun T =>
                  ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2)) +
               p * (1 - p) * bernoulliProb Esh p (fun T =>
                  ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (insert e S1 ∪ T1) ∧ B (S2 ∪ T2)) +
               p * (1 - p) * bernoulliProb Esh p (fun T =>
                  ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (insert e S2 ∪ T2)) +
               p ^ 2 * bernoulliProb Esh p (fun T =>
                  ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (insert e S1 ∪ T1) ∧ B (insert e S2 ∪ T2))) := by
          rw [hsum_ins]
          simp_rw [hsum_ins]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hc : (insert e Edu).card = Edu.card + 1 := Finset.card_insert_of_notMem hhe
          have hw0 : ∀ S ∈ Edu.powerset,
              p ^ S.card * (1 - p) ^ ((insert e Edu).card - S.card) =
              (1 - p) * (p ^ S.card * (1 - p) ^ (Edu.card - S.card)) := by
            intro S hS
            have hle : S.card ≤ Edu.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
            rw [hc, show Edu.card + 1 - S.card = (Edu.card - S.card) + 1 by omega, pow_succ]; ring
          have hw1 : ∀ S ∈ Edu.powerset,
              p ^ (insert e S).card * (1 - p) ^ ((insert e Edu).card - (insert e S).card) =
              p * (p ^ S.card * (1 - p) ^ (Edu.card - S.card)) := by
            intro S hS
            have hn : e ∉ S := fun hm => hhe (Finset.mem_powerset.mp hS hm)
            rw [Finset.card_insert_of_notMem hn, hc, Nat.succ_sub_succ, pow_succ]; ring
          have h00_s : ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
              (p ^ S1.card * (1 - p) ^ ((insert e Edu).card - S1.card)) *
              (p ^ S2.card * (1 - p) ^ ((insert e Edu).card - S2.card)) *
              bernoulliProb Esh p (fun T => ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2)) =
              ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
              (p ^ S1.card * (1 - p) ^ (Edu.card - S1.card)) *
              (p ^ S2.card * (1 - p) ^ (Edu.card - S2.card)) *
              ((1 - p) ^ 2 * bernoulliProb Esh p (fun T => ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (S2 ∪ T2))) :=
            Finset.sum_congr rfl fun S1 h1 => Finset.sum_congr rfl fun S2 h2 => by
              rw [hw0 S1 h1, hw0 S2 h2]; ring
          have h01_s : ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
              (p ^ S1.card * (1 - p) ^ ((insert e Edu).card - S1.card)) *
              (p ^ (insert e S2).card * (1 - p) ^ ((insert e Edu).card - (insert e S2).card)) *
              bernoulliProb Esh p (fun T => ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (insert e S2 ∪ T2)) =
              ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
              (p ^ S1.card * (1 - p) ^ (Edu.card - S1.card)) *
              (p ^ S2.card * (1 - p) ^ (Edu.card - S2.card)) *
              (p * (1 - p) * bernoulliProb Esh p (fun T => ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (S1 ∪ T1) ∧ B (insert e S2 ∪ T2))) :=
            Finset.sum_congr rfl fun S1 h1 => Finset.sum_congr rfl fun S2 h2 => by
              rw [hw0 S1 h1, hw1 S2 h2]; ring
          have h10_s : ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
              (p ^ (insert e S1).card * (1 - p) ^ ((insert e Edu).card - (insert e S1).card)) *
              (p ^ S2.card * (1 - p) ^ ((insert e Edu).card - S2.card)) *
              bernoulliProb Esh p (fun T => ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (insert e S1 ∪ T1) ∧ B (S2 ∪ T2)) =
              ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
              (p ^ S1.card * (1 - p) ^ (Edu.card - S1.card)) *
              (p ^ S2.card * (1 - p) ^ (Edu.card - S2.card)) *
              (p * (1 - p) * bernoulliProb Esh p (fun T => ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (insert e S1 ∪ T1) ∧ B (S2 ∪ T2))) :=
            Finset.sum_congr rfl fun S1 h1 => Finset.sum_congr rfl fun S2 h2 => by
              rw [hw1 S1 h1, hw0 S2 h2]; ring
          have h11_s : ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
              (p ^ (insert e S1).card * (1 - p) ^ ((insert e Edu).card - (insert e S1).card)) *
              (p ^ (insert e S2).card * (1 - p) ^ ((insert e Edu).card - (insert e S2).card)) *
              bernoulliProb Esh p (fun T => ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (insert e S1 ∪ T1) ∧ B (insert e S2 ∪ T2)) =
              ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
              (p ^ S1.card * (1 - p) ^ (Edu.card - S1.card)) *
              (p ^ S2.card * (1 - p) ^ (Edu.card - S2.card)) *
              (p ^ 2 * bernoulliProb Esh p (fun T => ∃ T1 T2, Disjoint T1 T2 ∧ T1 ⊆ T ∧ T2 ⊆ T ∧ A (insert e S1 ∪ T1) ∧ B (insert e S2 ∪ T2))) :=
            Finset.sum_congr rfl fun S1 h1 => Finset.sum_congr rfl fun S2 h2 => by
              rw [hw1 S1 h1, hw1 S2 h2]; ring
          rw [h00_s, h01_s, h10_s, h11_s]
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ => by ring
        rw [hrhs_eq]
        refine Finset.sum_le_sum fun S1 _ => Finset.sum_le_sum fun S2 _ => ?_
        exact mul_le_mul_of_nonneg_left (hterm S1 S2)
          (mul_nonneg (bernoulliProb_weight_nonneg hp0 hp1) (bernoulliProb_weight_nonneg hp0 hp1))
      -- Apply IH to (Esh, insert e Edu) and collapse the e factor!
      have hih := ih (insert e Edu) (by
        rw [Finset.disjoint_insert_right]; exact ⟨he, hdisj'⟩)
      refine le_trans hsplit_le (le_trans hih ?_)
      have hsum_ins : ∀ (g : Finset α → ℝ),
          ∑ S ∈ (insert e Edu).powerset, g S =
            ∑ S ∈ Edu.powerset, g S + ∑ S ∈ Edu.powerset, g (insert e S) := by
        intro g
        rw [Finset.powerset_insert, Finset.sum_union]
        · congr 1
          rw [Finset.sum_image]
          intro S1 h1 S2 h2 heq
          have hn1 : e ∉ S1 := fun hm => hhe (Finset.mem_powerset.mp h1 hm)
          have hn2 : e ∉ S2 := fun hm => hhe (Finset.mem_powerset.mp h2 hm)
          have := congrArg (fun T => T.erase e) heq
          simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this
        · rw [Finset.disjoint_left]
          intro S h1 h2
          simp only [Finset.mem_powerset, Finset.mem_image] at h1 h2
          rcases h2 with ⟨T, _, rfl⟩
          exact hhe (h1 (Finset.mem_insert_self e T))
      have hc : (insert e Edu).card = Edu.card + 1 := Finset.card_insert_of_notMem hhe
      have hfac : ∀ (f : Finset α → Finset α → ℝ),
          (∑ S1 ∈ (insert e Edu).powerset, ∑ S2 ∈ (insert e Edu).powerset,
            (p ^ S1.card * (1 - p) ^ ((insert e Edu).card - S1.card)) *
            (p ^ S2.card * (1 - p) ^ ((insert e Edu).card - S2.card)) *
            bernoulliProb Esh p (fun T => A (S1 ∪ T)) *
            bernoulliProb Esh p (fun T => B (S2 ∪ T))) =
          ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
            (p ^ S1.card * (1 - p) ^ (Edu.card - S1.card)) *
            (p ^ S2.card * (1 - p) ^ (Edu.card - S2.card)) *
            bernoulliProb (insert e Esh) p (fun T => A (S1 ∪ T)) *
            bernoulliProb (insert e Esh) p (fun T => B (S2 ∪ T)) := by
        intro _
        rw [hsum_ins]
        simp_rw [hsum_ins, Finset.sum_add_distrib]
        have hcollapse_1 : ∀ S1 ∈ Edu.powerset,
            (p ^ S1.card * (1 - p) ^ ((insert e Edu).card - S1.card)) *
              bernoulliProb Esh p (fun T => A (S1 ∪ T)) +
            (p ^ (insert e S1).card * (1 - p) ^ ((insert e Edu).card - (insert e S1).card)) *
              bernoulliProb Esh p (fun T => A (insert e S1 ∪ T)) =
            (p ^ S1.card * (1 - p) ^ (Edu.card - S1.card)) *
              bernoulliProb (insert e Esh) p (fun T => A (S1 ∪ T)) := by
          intro S1 hS1
          have hn1 : e ∉ S1 := fun hm => hhe (Finset.mem_powerset.mp hS1 hm)
          have hle1 : S1.card ≤ Edu.card := Finset.card_le_card (Finset.mem_powerset.mp hS1)
          rw [bernoulliProb_insert he p (fun T => A (S1 ∪ T))]
          have hcon : bernoulliProb Esh p (fun T => A (S1 ∪ insert e T)) =
              bernoulliProb Esh p (fun T => A (insert e S1 ∪ T)) :=
            bernoulliProb_congr _ _ fun T _ => by rw [Finset.union_insert, Finset.insert_union]
          rw [hcon, Finset.card_insert_of_notMem hn1, hc, Nat.succ_sub_succ,
              show Edu.card + 1 - S1.card = (Edu.card - S1.card) + 1 by omega, pow_succ, pow_succ]
          ring
        have hcollapse_2 : ∀ S2 ∈ Edu.powerset,
            (p ^ S2.card * (1 - p) ^ ((insert e Edu).card - S2.card)) *
              bernoulliProb Esh p (fun T => B (S2 ∪ T)) +
            (p ^ (insert e S2).card * (1 - p) ^ ((insert e Edu).card - (insert e S2).card)) *
              bernoulliProb Esh p (fun T => B (insert e S2 ∪ T)) =
            (p ^ S2.card * (1 - p) ^ (Edu.card - S2.card)) *
              bernoulliProb (insert e Esh) p (fun T => B (S2 ∪ T)) := by
          intro S2 hS2
          have hn2 : e ∉ S2 := fun hm => hhe (Finset.mem_powerset.mp hS2 hm)
          have hle2 : S2.card ≤ Edu.card := Finset.card_le_card (Finset.mem_powerset.mp hS2)
          rw [bernoulliProb_insert he p (fun T => B (S2 ∪ T))]
          have hcon : bernoulliProb Esh p (fun T => B (S2 ∪ insert e T)) =
              bernoulliProb Esh p (fun T => B (insert e S2 ∪ T)) :=
            bernoulliProb_congr _ _ fun T _ => by rw [Finset.union_insert, Finset.insert_union]
          rw [hcon, Finset.card_insert_of_notMem hn2, hc, Nat.succ_sub_succ,
              show Edu.card + 1 - S2.card = (Edu.card - S2.card) + 1 by omega, pow_succ, pow_succ]
          ring
        calc
          ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset, _ +
            ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset, _ +
            (∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset, _ +
              ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset, _)
              = ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset,
                  ((p ^ S1.card * (1 - p) ^ ((insert e Edu).card - S1.card)) *
                    bernoulliProb Esh p (fun T => A (S1 ∪ T)) +
                   (p ^ (insert e S1).card * (1 - p) ^ ((insert e Edu).card - (insert e S1).card)) *
                    bernoulliProb Esh p (fun T => A (insert e S1 ∪ T))) *
                  ((p ^ S2.card * (1 - p) ^ ((insert e Edu).card - S2.card)) *
                    bernoulliProb Esh p (fun T => B (S2 ∪ T)) +
                   (p ^ (insert e S2).card * (1 - p) ^ ((insert e Edu).card - (insert e S2).card)) *
                    bernoulliProb Esh p (fun T => B (insert e S2 ∪ T))) := by
                  simp only [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ => by ring
          _ = ∑ S1 ∈ Edu.powerset, ∑ S2 ∈ Edu.powerset, _ :=
                Finset.sum_congr rfl fun S1 h1 => Finset.sum_congr rfl fun S2 h2 => by
                  rw [hcollapse_1 S1 h1, hcollapse_2 S2 h2]; ring
      rw [hfac (fun _ _ => 0)]
  have h := hdup E ∅ (Finset.disjoint_empty_right E)
  unfold bkSplitProb at h
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
    pow_zero, mul_one, Finset.empty_union, one_mul] at h
  exact h

/-- Disjoint occurrence of a finite family of events. -/
private def disjointOccFamily {α β : Type*} [DecidableEq α]
    (I : Finset β) (A : β → Finset α → Prop) (S : Finset α) : Prop :=
  ∃ f : β → Finset α,
    (I : Set β).PairwiseDisjoint f ∧ (∀ i ∈ I, f i ⊆ S) ∧ (∀ i ∈ I, A i (f i))

/-- Iterated BK inequality for a finite family of increasing events. -/
private lemma bernoulliProb_bk_finset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset β) (A : β → Finset α → Prop)
    (hA : ∀ i ∈ I, IsIncreasing (A i)) :
    bernoulliProb E p (disjointOccFamily I A) ≤ ∏ i ∈ I, bernoulliProb E p (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have : bernoulliProb E p (disjointOccFamily (∅ : Finset β) A) = bernoulliProb E p (fun _ => True) :=
      bernoulliProb_congr E p fun S _ => by simp [disjointOccFamily]
    rw [this, bernoulliProb_true]
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi]
    have hsub : bernoulliProb E p (disjointOccFamily (insert i I) A) ≤
        bernoulliProb E p (disjointOcc (A i) (disjointOccFamily I A)) := by
      refine bernoulliProb_mono E hp0 hp1 fun S _ => ?_
      rintro ⟨f, hpd, hfS, hfA⟩
      refine ⟨f i, I.biUnion f, ?_, hfS i (Finset.mem_insert_self i I),
        Finset.biUnion_subset.mpr fun j hj => hfS j (Finset.mem_insert_of_mem hj),
        hfA i (Finset.mem_insert_self i I),
        ⟨f, hpd.subset (Finset.subset_insert i I),
          fun j hj => Finset.subset_biUnion_of_mem f hj,
          fun j hj => hfA j (Finset.mem_insert_of_mem hj)⟩⟩
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hpd (Finset.mem_insert_self i I) (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have hinc_I : IsIncreasing (disjointOccFamily I A) := by
      rintro S T hST ⟨f, hpd, hfS, hfA⟩
      exact ⟨f, hpd, fun j hj => (hfS j hj).trans hST, hfA⟩
    calc
      bernoulliProb E p (disjointOccFamily (insert i I) A)
          ≤ bernoulliProb E p (disjointOcc (A i) (disjointOccFamily I A)) := hsub
      _ ≤ bernoulliProb E p (A i) * bernoulliProb E p (disjointOccFamily I A) :=
            bernoulliProb_bk E hp0 hp1 (hA i (Finset.mem_insert_self i I)) hinc_I
      _ ≤ bernoulliProb E p (A i) * ∏ j ∈ I, bernoulliProb E p (A j) :=
            mul_le_mul_of_nonneg_left (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))
              (bernoulliProb_nonneg E hp0 hp1 _)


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

/-- Erdos-Rado sunflower lemma: any finite family of sets of size ≤ r with cardinality
> r! * (k - 1)^r contains a sunflower of k distinct sets (k ≥ 2). -/
private lemma erdos_rado_sunflower {α : Type*} [DecidableEq α] :
    ∀ (r k : ℕ) (_ : 2 ≤ k) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card ≤ r) →
      Nat.factorial r * (k - 1) ^ r < F.card →
      ∃ (C : Finset α) (S : Finset (Finset α)),
        S ⊆ F ∧ S.card = k ∧
        (∀ A ∈ S, C ⊆ A) ∧
        (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint (A \ C) (B \ C))
  | 0, k, hk, F, hsz, hcard => by
    exfalso
    have hsub : F ⊆ {∅} := fun A hA => by
      have := hsz A hA; simp only [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (by omega)
    have hle : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    simp only [Nat.factorial_zero, pow_zero, mul_one] at hcard
    omega
  | r + 1, k, hk, F, hsz, hcard => by
    have hfact_eq : Nat.factorial (r + 1) * (k - 1) ^ (r + 1) =
        ((r + 1) * (k - 1)) * (Nat.factorial r * (k - 1) ^ r) := by
      rw [Nat.factorial_succ, pow_succ]; ring
    by_cases hempty : (∅ : Finset α) ∈ F
    · let F' := F.erase ∅
      rcases max_pairwise_disjoint_finset F' with ⟨D, hDF', hDpd, hDmax⟩
      by_cases hDk : k - 1 ≤ D.card
      · obtain ⟨S0, hS0D, hS0c⟩ := Finset.exists_subset_card_eq hDk
        have hnot_e : (∅ : Finset α) ∉ S0 := fun hm =>
          (Finset.mem_erase.mp (hDF' (hS0D hm))).1 rfl
        refine ⟨∅, insert ∅ S0, Finset.insert_subset hempty (hS0D.trans (hDF'.trans (Finset.erase_subset _ _))),
          by rw [Finset.card_insert_of_notMem hnot_e, hS0c]; omega,
          fun _ _ => Finset.empty_subset _, ?_⟩
        intro A hA B hB hne
        simp only [Finset.sdiff_empty]
        rcases Finset.mem_insert.mp hA with rfl | hAS <;> rcases Finset.mem_insert.mp hB with rfl | hBS
        · exact (hne rfl).elim
        · exact Finset.disjoint_empty_left B
        · exact Finset.disjoint_empty_right A
        · exact hDpd A (hS0D hAS) B (hS0D hBS) hne
      · push Not at hDk
        have hDle : D.card ≤ k - 2 := by omega
        let U := D.biUnion id
        have hUle : U.card ≤ (k - 2) * (r + 1) := by
          calc U.card ≤ ∑ A ∈ D, A.card := Finset.card_biUnion_le
            _ ≤ ∑ _A ∈ D, (r + 1) := Finset.sum_le_sum fun A hA => hsz A (Finset.erase_subset _ _ (hDF' hA))
            _ = D.card * (r + 1) := by simp
            _ ≤ (k - 2) * (r + 1) := Nat.mul_le_mul_right _ hDle
        have hcov : F' ⊆ U.biUnion (fun x => F'.filter (fun A => x ∈ A)) := by
          intro A hA
          have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1
          rcases hDmax A hA hAne with ⟨B, hBD, hnd⟩
          rcases Finset.not_disjoint_iff.mp hnd with ⟨x, hxA, hxB⟩
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨B, hBD, hxB⟩, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
        have hsum_ge : F'.card ≤ ∑ x ∈ U, (F'.filter (fun A => x ∈ A)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        have hF'_card : F.card - 1 = F'.card := by rw [Finset.card_erase_of_mem hempty]
        have hpos_m : 1 ≤ Nat.factorial r * (k - 1) ^ r :=
          Nat.mul_pos (Nat.factorial_pos r) (pow_pos (by omega) r)
        have hstrict : U.card * (Nat.factorial r * (k - 1) ^ r) < ∑ x ∈ U, (F'.filter (fun A => x ∈ A)).card := by
          calc U.card * (Nat.factorial r * (k - 1) ^ r)
              ≤ (k - 2) * (r + 1) * (Nat.factorial r * (k - 1) ^ r) := Nat.mul_le_mul_right _ hUle
            _ < ((r + 1) * (k - 1)) * (Nat.factorial r * (k - 1) ^ r) := by
                have hlt1 : (k - 2) * (r + 1) < (r + 1) * (k - 1) := by
                  rw [mul_comm (r + 1)]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
                exact Nat.mul_lt_mul_of_pos_right hlt1 hpos_m
            _ = Nat.factorial (r + 1) * (k - 1) ^ (r + 1) := hfact_eq.symm
            _ ≤ F.card - 1 := by omega
            _ = F'.card := hF'_card
            _ ≤ ∑ x ∈ U, (F'.filter (fun A => x ∈ A)).card := hsum_ge
        have hex_x : ∃ x ∈ U, Nat.factorial r * (k - 1) ^ r < (F'.filter (fun A => x ∈ A)).card := by
          by_contra hall; push Not at hall
          have hle : ∑ x ∈ U, (F'.filter (fun A => x ∈ A)).card ≤ U.card * (Nat.factorial r * (k - 1) ^ r) := by
            calc ∑ x ∈ U, (F'.filter (fun A => x ∈ A)).card
                ≤ ∑ _x ∈ U, (Nat.factorial r * (k - 1) ^ r) := Finset.sum_le_sum hall
              _ = U.card * (Nat.factorial r * (k - 1) ^ r) := by simp
          omega
        rcases hex_x with ⟨x, _, hx_gt⟩
        let Fx := (F'.filter (fun A => x ∈ A)).image (fun A => A.erase x)
        have hFx_card : Fx.card = (F'.filter (fun A => x ∈ A)).card :=
          Finset.card_image_of_injOn fun A hA B hB heq => by
            have h1 := (Finset.mem_filter.mp hA).2; have h2 := (Finset.mem_filter.mp hB).2
            rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
        have hFx_sz : ∀ B ∈ Fx, B.card ≤ r := fun B hB => by
          rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
          have h1 := hsz A (Finset.erase_subset _ _ (Finset.mem_filter.mp hA).1)
          have h2 : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem (Finset.mem_filter.mp hA).2
          omega
        rcases erdos_rado_sunflower r k hk Fx hFx_sz (by omega) with ⟨C', S', hS'F, hS'c, hC'sub, hS'disj⟩
        refine ⟨insert x C', S'.image (insert x), ?_, ?_, ?_, ?_⟩
        · intro A hA; rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
          rcases Finset.mem_image.mp (hS'F hB) with ⟨A0, hA0, rfl⟩
          rw [Finset.insert_erase (Finset.mem_filter.mp hA0).2]
          exact Finset.erase_subset _ _ (Finset.mem_filter.mp hA0).1
        · rw [Finset.card_image_of_injOn fun B1 h1 B2 h2 heq => ?_, hS'c]
          have hn1 : x ∉ B1 := by rcases Finset.mem_image.mp (hS'F h1) with ⟨A0, _, rfl⟩; exact Finset.notMem_erase _ _
          have hn2 : x ∉ B2 := by rcases Finset.mem_image.mp (hS'F h2) with ⟨A0, _, rfl⟩; exact Finset.notMem_erase _ _
          have := congrArg (fun s => s.erase x) heq
          simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this
        · intro A hA; rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
          exact Finset.insert_subset_insert x (hC'sub B hB)
        · intro A1 h1 A2 h2 hne
          rcases Finset.mem_image.mp h1 with ⟨B1, hB1, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨B2, hB2, rfl⟩
          have hd := hS'disj B1 hB1 B2 hB2 (fun h => hne (by rw [h]))
          have hn1 : x ∉ B1 := by rcases Finset.mem_image.mp (hS'F hB1) with ⟨A0, _, rfl⟩; exact Finset.notMem_erase _ _
          have hn2 : x ∉ B2 := by rcases Finset.mem_image.mp (hS'F hB2) with ⟨A0, _, rfl⟩; exact Finset.notMem_erase _ _
          have hs1 : insert x B1 \ insert x C' = B1 \ C' := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hz, hnot⟩; exact (hnot (Or.inl rfl)).elim; exact ⟨hz, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hz, hnot⟩; exact ⟨Or.inr hz, by rintro (rfl | h); exact hn1 hz; exact hnot h⟩
          have hs2 : insert x B2 \ insert x C' = B2 \ C' := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hz, hnot⟩; exact (hnot (Or.inl rfl)).elim; exact ⟨hz, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hz, hnot⟩; exact ⟨Or.inr hz, by rintro (rfl | h); exact hn2 hz; exact hnot h⟩
          rwa [hs1, hs2]
    · rcases max_pairwise_disjoint_finset F with ⟨D, hDF, hDpd, hDmax⟩
      by_cases hDk : k ≤ D.card
      · obtain ⟨S0, hS0D, hS0c⟩ := Finset.exists_subset_card_eq hDk
        exact ⟨∅, S0, hS0D.trans hDF, hS0c, fun _ _ => Finset.empty_subset _,
          fun A hA B hB hne => by simpa using hDpd A (hS0D hA) B (hS0D hB) hne⟩
      · push Not at hDk
        have hDle : D.card ≤ k - 1 := by omega
        let U := D.biUnion id
        have hUle : U.card ≤ (k - 1) * (r + 1) := by
          calc U.card ≤ ∑ A ∈ D, A.card := Finset.card_biUnion_le
            _ ≤ ∑ _A ∈ D, (r + 1) := Finset.sum_le_sum fun A hA => hsz A (hDF hA)
            _ = D.card * (r + 1) := by simp
            _ ≤ (k - 1) * (r + 1) := Nat.mul_le_mul_right _ hDle
        have hcov : F ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
          intro A hA
          have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he => hempty (he ▸ hA)
          rcases hDmax A hA hAne with ⟨B, hBD, hnd⟩
          rcases Finset.not_disjoint_iff.mp hnd with ⟨x, hxA, hxB⟩
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨B, hBD, hxB⟩, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
        have hsum_ge : F.card ≤ ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        have hstrict : U.card * (Nat.factorial r * (k - 1) ^ r) < ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card := by
          calc U.card * (Nat.factorial r * (k - 1) ^ r)
              ≤ (k - 1) * (r + 1) * (Nat.factorial r * (k - 1) ^ r) := Nat.mul_le_mul_right _ hUle
            _ = ((r + 1) * (k - 1)) * (Nat.factorial r * (k - 1) ^ r) := by ring
            _ = Nat.factorial (r + 1) * (k - 1) ^ (r + 1) := hfact_eq.symm
            _ < F.card := hcard
            _ ≤ ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card := hsum_ge
        have hex_x : ∃ x ∈ U, Nat.factorial r * (k - 1) ^ r < (F.filter (fun A => x ∈ A)).card := by
          by_contra hall; push Not at hall
          have hle : ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card ≤ U.card * (Nat.factorial r * (k - 1) ^ r) := by
            calc ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card
                ≤ ∑ _x ∈ U, (Nat.factorial r * (k - 1) ^ r) := Finset.sum_le_sum hall
              _ = U.card * (Nat.factorial r * (k - 1) ^ r) := by simp
          omega
        rcases hex_x with ⟨x, _, hx_gt⟩
        let Fx := (F.filter (fun A => x ∈ A)).image (fun A => A.erase x)
        have hFx_card : Fx.card = (F.filter (fun A => x ∈ A)).card :=
          Finset.card_image_of_injOn fun A hA B hB heq => by
            have h1 := (Finset.mem_filter.mp hA).2; have h2 := (Finset.mem_filter.mp hB).2
            rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
        have hFx_sz : ∀ B ∈ Fx, B.card ≤ r := fun B hB => by
          rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
          have h1 := hsz A (Finset.mem_filter.mp hA).1
          have h2 : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem (Finset.mem_filter.mp hA).2
          omega
        rcases erdos_rado_sunflower r k hk Fx hFx_sz (by omega) with ⟨C', S', hS'F, hS'c, hC'sub, hS'disj⟩
        refine ⟨insert x C', S'.image (insert x), ?_, ?_, ?_, ?_⟩
        · intro A hA; rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
          rcases Finset.mem_image.mp (hS'F hB) with ⟨A0, hA0, rfl⟩
          rw [Finset.insert_erase (Finset.mem_filter.mp hA0).2]
          exact (Finset.mem_filter.mp hA0).1
        · rw [Finset.card_image_of_injOn fun B1 h1 B2 h2 heq => ?_, hS'c]
          have hn1 : x ∉ B1 := by rcases Finset.mem_image.mp (hS'F h1) with ⟨A0, _, rfl⟩; exact Finset.notMem_erase _ _
          have hn2 : x ∉ B2 := by rcases Finset.mem_image.mp (hS'F h2) with ⟨A0, _, rfl⟩; exact Finset.notMem_erase _ _
          have := congrArg (fun s => s.erase x) heq
          simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this
        · intro A hA; rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
          exact Finset.insert_subset_insert x (hC'sub B hB)
        · intro A1 h1 A2 h2 hne
          rcases Finset.mem_image.mp h1 with ⟨B1, hB1, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨B2, hB2, rfl⟩
          have hd := hS'disj B1 hB1 B2 hB2 (fun h => hne (by rw [h]))
          have hn1 : x ∉ B1 := by rcases Finset.mem_image.mp (hS'F hB1) with ⟨A0, _, rfl⟩; exact Finset.notMem_erase _ _
          have hn2 : x ∉ B2 := by rcases Finset.mem_image.mp (hS'F hB2) with ⟨A0, _, rfl⟩; exact Finset.notMem_erase _ _
          have hs1 : insert x B1 \ insert x C' = B1 \ C' := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hz, hnot⟩; exact (hnot (Or.inl rfl)).elim; exact ⟨hz, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hz, hnot⟩; exact ⟨Or.inr hz, by rintro (rfl | h); exact hn1 hz; exact hnot h⟩
          have hs2 : insert x B2 \ insert x C' = B2 \ C' := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hz, hnot⟩; exact (hnot (Or.inl rfl)).elim; exact ⟨hz, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hz, hnot⟩; exact ⟨Or.inr hz, by rintro (rfl | h); exact hn2 hz; exact hnot h⟩
          rwa [hs1, hs2]

/-- Free edges outside P.U (edges with at least one endpoint outside U). -/

private theorem solve_H3 : OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro α _ E p hp0 hp1 U D hU hD
    have h := bernoulliProb_harris_inc_dec E hp0 hp1 hU hD
    refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
    · unfold bernoulliProb
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h1 : U S <;> by_cases h2 : D S <;> simp [h1, h2]
    · congr 1 <;> (unfold bernoulliProb; refine Finset.sum_congr rfl fun S _ => ?_; split_ifs <;> rfl)
  · intro α β _ _ E p hp0 hp1 I A hA
    have h := bernoulliProb_bk_finset E hp0 hp1 I A hA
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
  · intro α _ r k hk F hsz hcard
    exact erdos_rado_sunflower r k hk F hsz hcard

end ShelahSpencerStepH3

theorem OMA.solution : OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H3 :=
  ShelahSpencerStepH3.solve_H3
