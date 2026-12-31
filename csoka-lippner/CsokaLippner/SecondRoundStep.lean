/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.EdgeSums

@[expose] public section

/-!
# One step of the second round

The growth of `X` and `B`, the comparison of degrees and inequality (7), for the process without
forbidden edges and with any number of starting vertices.
-/

namespace CsokaLippner
open Classical
variable {V : Type*} [Fintype V] {G M : SimpleGraph V} {S : Set V} {X : ℕ → Set V} {d n : ℕ}
  {x v : V}

/-- What the absence of short augmenting paths gives at step `n`: no vertex of `S` is a head, and
every outer neighbour of an end of an even path is matched. -/
structure NoShortAugmenting (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V) (n : ℕ) : Prop where
  noS : ∀ s ∈ S, ¬ IsHead G M S X (n+1) s
  mate : ∀ u, u ∈ TailSet G M S X n ∪ BothSet G M S X n → ∀ o ∉ X n, G.Adj u o → ∃ w, M.Adj o w

/-- `TT`: the tough vertices. -/
def TT (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V) (n : ℕ) : Set V :=
  {x | IsTough G M S X n x}

/-- `TM`: the vertices of `T_n ∪ S` that are not tough. -/
def TM (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V) (n : ℕ) : Set V :=
  TailSet G M S X n \ TT G M S X n

variable (H : Process G M S X fun _ => ∅)
include H

omit [Fintype V] H in
lemma TT_sub : TT G M S X n ⊆ TailSet G M S X n := fun _ h => h.1

omit H [Fintype V] in
lemma not_isHead_tailSet (H : Process G M S X fun _ => ∅) (hL : NoShortAugmenting G M S X n)
    (hx : x ∈ TailSet G M S X n) :
    ¬ IsHead G M S X n x := by
  rcases hx with h | h
  · exact fun h' => hL.noS x h (H.isHead_mono (Nat.le_succ n) h')
  · exact h.2

omit [Fintype V] in
lemma disjoint_tailSet_bothSet (hL : NoShortAugmenting G M S X n) :
    Disjoint (TailSet G M S X n) (BothSet G M S X n) :=
  Set.disjoint_left.2 fun _ h h' => not_isHead_tailSet H hL h h'.1

omit [Fintype V] in
lemma disjoint_tailSet_headSet (hL : NoShortAugmenting G M S X n) :
    Disjoint (TailSet G M S X n) (HeadSet G M S X n) :=
  Set.disjoint_left.2 fun _ h h' => not_isHead_tailSet H hL h h'.1

omit [Fintype V] H in
lemma disjoint_headSet_bothSet : Disjoint (HeadSet G M S X n) (BothSet G M S X n) :=
  Set.disjoint_left.2 fun _ h h' => h.2 h'.2

omit [Fintype V] in
lemma X_eq : X n = TailSet G M S X n ∪ HeadSet G M S X n ∪ BothSet G M S X n := by
  ext v
  constructor
  · intro hv
    by_cases h1 : IsHead G M S X n v <;> by_cases h2 : IsTail G M S X n v
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨h2, h1⟩))
    · rcases H.reach hv with h | ⟨w, hw, h | h⟩
      · exact Or.inl (Or.inl (Or.inl h))
      · exact absurd h h2
      · exact absurd (H.isTail_partner h hw.symm) h1
  · rintro ((h | h) | h)
    · exact H.tailSet_sub h
    · obtain ⟨⟨_, _, _, _, _, h⟩, _⟩ := h; exact h.right_mem
    · exact Process.bothSet_sub h

omit [Fintype V] in
/-- If a vertex of `T_n ∪ S` is a head at time `n + 1`, it belongs to `B` at that time. -/
lemma mem_bothSet_succ (hL : NoShortAugmenting G M S X n) (hx : x ∈ TailSet G M S X n)
    (h : IsHead G M S X (n+1) x) :
    x ∈ BothSet G M S X (n+1) := by
  rcases hx with h' | h'
  · exact absurd h (hL.noS x h')
  · exact ⟨h, H.isTail_mono (Nat.le_succ n) h'.1⟩

/-- `|T_n| = |H_n|`, by the matching. -/
lemma card_tailSet (hL : NoShortAugmenting G M S X n) :
    (TailSet G M S X n).ncard = (HeadSet G M S X n).ncard + S.ncard := by
  have h1 : TailSet G M S X n = {v | IsTail G M S X n v ∧ ¬ IsHead G M S X n v} ∪ S := by
    ext v; exact or_comm
  have h2 : Disjoint {v | IsTail G M S X n v ∧ ¬ IsHead G M S X n v} S :=
    Set.disjoint_left.2 fun v h h' => H.isTail_not_S h.1 h'
  rw [h1, Set.ncard_union_eq h2 (Set.toFinite _) (Set.toFinite _)]
  congr 1
  have hm : ∀ v, v ∈ {v | IsTail G M S X n v ∧ ¬ IsHead G M S X n v} → ∃ w, M.Adj v w :=
    fun v h => Process.isTail_matched h.1
  choose! f hf using hm
  refine Set.ncard_congr (fun v _ => f v) ?_ ?_ ?_
  · intro v hv
    exact ⟨H.isTail_partner hv.1 (hf v hv), fun h => hv.2 (H.isTail_partner h (hf v hv).symm)⟩
  · intro v w hv hw h
    exact H.matching.2 _ _ _ (hf v hv).symm (by rw [h]; exact (hf w hw).symm)
  · intro w hw
    have hwX : w ∈ X n := by rw [X_eq H]; exact Or.inl (Or.inr hw)
    have : ∃ v, M.Adj w v := by
      rcases H.reach hwX with h | ⟨v, hv, _⟩
      · exact absurd (H.isHead_mono (Nat.le_succ n) hw.1) (hL.noS w h)
      · exact ⟨v, hv⟩
    obtain ⟨v, hv⟩ := this
    have hv' : v ∈ {v | IsTail G M S X n v ∧ ¬ IsHead G M S X n v} :=
      ⟨H.isHead_partner hw.1 hv, fun h => hw.2 (H.isHead_partner h hv.symm)⟩
    exact ⟨v, hv', H.matching.2 _ _ _ (hf v hv') hv.symm⟩

omit [Fintype V] in
/-- The growth of `X`: the outer end of an edge from `T_n ∪ S ∪ B_n` belongs to the next set. -/
lemma mem_X_succ (hL : NoShortAugmenting G M S X n) {u o : V}
    (hu : u ∈ TailSet G M S X n ∪ BothSet G M S X n)
    (ho : o ∉ X n) (huo : G.Adj u o) : o ∈ X (n+1) := by
  obtain ⟨w, hw⟩ := hL.mate u hu o ho huo
  have hwX : w ∉ X n := fun h => ho (H.partner h hw.symm)
  have hP : ∃ l ≤ 2*n, l % 2 = 0 ∧ ∃ s ∈ S, AltReach G M 0 (X n) s u l := by
    rcases hu with h | h
    · obtain ⟨h1, h2, h3⟩ := H.ell_spec h; exact ⟨_, h2, h1, h3⟩
    · obtain ⟨l, h1, _, h2, h3⟩ := h.2; exact ⟨l, h1, h2, h3⟩
  obtain ⟨l, hl, hl2, s, hs, p, hp, e0, e1, hpX⟩ := hP
  obtain ⟨m, rfl⟩ : ∃ m, l = 2*m := ⟨l/2, by omega⟩
  have huM : ¬ M.Adj u o := fun h => ho (H.partner (e1 ▸ hpX _ le_rfl) h)
  let p' : ℕ → V := fun i => if i ≤ 2*m then p i else if i = 2*m+1 then o else w
  have p1 : ∀ i ≤ 2*m, p' i = p i := fun i hi => ite_eq_left hi
  have p2 : p' (2*m+1) = o := by simp [p']
  have p3 : p' (2*m+2) = w := by simp [p']
  rw [H.succ]
  refine Or.inr ⟨ho, w, hwX, hw, m, by omega, p', ⟨?_, ?_⟩, ?_, ?_, by simp, Or.inl ⟨p2, p3⟩⟩
  · have key : ∀ i j, i < j → j ≤ 2*m+2 → p' i ≠ p' j := by
      intro i j hij hj h
      rcases Nat.lt_or_ge (2*m) j with hj' | hj'
      · rcases Nat.lt_or_ge (2*m) i with hi' | hi'
        · rw [show i = 2*m+1 by omega, show j = 2*m+2 by omega, p2, p3] at h
          exact hw.ne h
        · rw [p1 i hi'] at h
          rcases (show j = 2*m+1 ∨ j = 2*m+2 by omega) with rfl | rfl
          · exact ho (p2 ▸ h ▸ hpX i hi')
          · exact hwX (p3 ▸ h ▸ hpX i hi')
      · rw [p1 i (by omega), p1 j hj'] at h
        have := hp.1 i (by omega) j hj' h; omega
    intro i hi j hj h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact key i j h' hj h
    · exact key j i h' hi h.symm
  · intro i hi
    rcases (show i < 2*m ∨ i = 2*m ∨ i = 2*m+1 by omega) with h | rfl | rfl
    · rw [p1 i h.le, p1 (i+1) h]; exact hp.2 i h
    · rw [p1 _ le_rfl, p2, e1]
      exact ⟨huo, by simp only [huM, false_iff]; omega⟩
    · rw [p2, p3]
      exact ⟨H.matching.1 hw, by simp only [hw, true_iff]; omega⟩
  · rw [p1 0 (by omega), e0]; exact hs
  · intro i hi; rw [p1 i hi]; exact hpX i hi

variable (hd : IsRegular G d)
include hd

omit H in
lemma ed_out_le {A : Set V} (h : ∀ u ∈ A, ∀ o ∉ X n, G.Adj u o → o ∈ X (n+1)) (hX : X n ⊆ X (n+1)) :
    ed G A (X n)ᶜ ≤ d * ((X (n+1)).ncard - (X n).ncard) := by
  rw [← Set.ncard_sdiff hX, ed_comm]
  exact (ed_mono (C := X (n+1) \ X n) (D := Set.univ) fun o ho u hu h' =>
      ⟨⟨h u hu o ho h'.symm, ho⟩, trivial⟩).trans
    (hd.univ _).le

/-- The growth of `B`: the edges within `T ∪ S` and between `B` and `TM` have an end in the next
`B`. The term `ed (T ∪ S) (T ∪ S)` counts each edge twice. -/
lemma bothSet_growth (hL : NoShortAugmenting G M S X n) :
    ed G (TailSet G M S X n) (TailSet G M S X n) + 2 * ed G (TM G M S X n) (BothSet G M S X n) ≤
      2 * d * ((BothSet G M S X (n+1)).ncard - (BothSet G M S X n).ncard) := by
  set D := TailSet G M S X n ∩ BothSet G M S X (n+1) with hD
  have h1 : ed G (TailSet G M S X n) (TailSet G M S X n) ≤ ed G D (TailSet G M S X n) +
      ed G (TailSet G M S X n) D :=
    ed_le_add fun a ha b hb hab => by
      rcases H.lemma_4_5 ha hb hab with h | h
      · exact Or.inl ⟨⟨ha, mem_bothSet_succ H hL ha h⟩, hb⟩
      · exact Or.inr ⟨ha, hb, mem_bothSet_succ H hL hb h⟩
  have h2 : ed G (TM G M S X n) (BothSet G M S X n) ≤ ed G D (BothSet G M S X n) :=
    ed_mono fun a ha b hb hab => by
      refine ⟨⟨ha.1, mem_bothSet_succ H hL ha.1 ?_⟩, hb⟩
      by_contra h
      exact ha.2 ⟨ha.1, ⟨b, hb, hab⟩, h⟩
  have h3 : ed G D (TailSet G M S X n) + ed G D (BothSet G M S X n) ≤ d * D.ncard := by
    rw [← ed_union_right (disjoint_tailSet_bothSet H hL)]; exact hd.le_left _ _
  have h4 : D.ncard ≤ (BothSet G M S X (n+1)).ncard - (BothSet G M S X n).ncard := by
    rw [← Set.ncard_sdiff (H.bothSet_mono (Nat.le_succ n))]
    exact Set.ncard_le_ncard (fun v hv => ⟨hv.2,
        Set.disjoint_left.1 (disjoint_tailSet_bothSet H hL) hv.1⟩)
      (Set.toFinite _)
  rw [ed_comm (TailSet G M S X n) D] at h1
  have h5 := Nat.mul_le_mul_left d h4
  rw [mul_assoc]; omega

/-- The comparison of the total degrees of `T ∪ S` and `H`. -/
theorem degree_balance (hL : NoShortAugmenting G M S X n) :
    ed G (X n) (X n)ᶜ + d * S.ncard + ed G (BothSet G M S X n)
        ((BothSet G M S X n)ᶜ \ TT G M S X n) ≤
      2 * d * ((X (n+1)).ncard - (X n).ncard) +
      2 * d * ((BothSet G M S X (n+1)).ncard - (BothSet G M S X n).ncard) +
      ed G (BothSet G M S X n) (TT G M S X n) := by
  have dTB := disjoint_tailSet_bothSet H hL
  have dTH := disjoint_tailSet_headSet H hL
  have dHB : Disjoint (HeadSet G M S X n) (BothSet G M S X n) := disjoint_headSet_bothSet
  have hXe := X_eq H (n := n)
  have hcard := card_tailSet H hL
  have gB := bothSet_growth H hd hL
  have gX := ed_out_le (X := X) (n := n) hd (fun u hu o ho h => mem_X_succ H hL hu ho h)
      (H.mono_succ n)
  set T := TailSet G M S X n
  set B := BothSet G M S X n
  set Q := HeadSet G M S X n
  set O := (X n)ᶜ with hO
  have hTT : TT G M S X n ⊆ T := TT_sub
  have hdO : Disjoint (T ∪ Q ∪ B) O := by rw [← hXe]; exact disjoint_compl_right
  have hu : (T ∪ Q ∪ B) ∪ O = Set.univ := by rw [← hXe]; exact Set.union_compl_self _
  have dTQB : Disjoint (T ∪ Q) B := Set.disjoint_union_left.2 ⟨dTB, dHB⟩
  have split : ∀ A, ed G A T + ed G A Q + ed G A B + ed G A O = d * A.ncard := by
    intro A
    rw [← ed_union_right dTH, ← ed_union_right dTQB, ← ed_union_right hdO, hu, hd.univ]
  have s1 := split T
  have s2 := split Q
  rw [hcard, Nat.mul_add] at s1
  have c1 := ed_comm (G := G) Q T
  have hbX : ed G (X n) O = ed G T O + ed G Q O + ed G B O := by
    rw [hXe, ed_union_left dTQB, ed_union_left dTH]
  rw [ed_union_left dTB] at gX
  have hTTM : T = TT G M S X n ∪ TM G M S X n := (Set.union_sdiff_cancel hTT).symm
  have hTB : ed G T B = ed G (TT G M S X n) B + ed G (TM G M S X n) B := by
    conv_lhs => rw [hTTM]
    exact ed_union_left Set.disjoint_sdiff_right
  have hY : ed G B (Bᶜ \ TT G M S X n) ≤ ed G B Q + ed G B (TM G M S X n) + ed G B O := by
    have h1 : Disjoint Q (TM G M S X n) := dTH.symm.mono_right Set.sdiff_subset
    have h2 : Disjoint (Q ∪ TM G M S X n) O :=
      hdO.mono_left (by
        rintro v (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h.1))
    rw [← ed_union_right h1, ← ed_union_right h2]
    refine ed_mono ?_
    rintro u hu' v ⟨hv1, hv2⟩ -
    refine ⟨hu', ?_⟩
    have : v ∈ (T ∪ Q ∪ B) ∪ O := hu ▸ trivial
    rcases this with ((h | h) | h) | h
    · exact Or.inl (Or.inr ⟨h, hv2⟩)
    · exact Or.inl (Or.inl h)
    · exact absurd h hv1
    · exact Or.inr h
  have c2 := ed_comm (G := G) B Q
  have c3 := ed_comm (G := G) B (TM G M S X n)
  have c4 := ed_comm (G := G) B (TT G M S X n)
  rw [mul_assoc] at gB ⊢
  rw [mul_assoc]
  omega

/-- Inequality (7) of the article. The predicate `small` selects the small families, and `Act` the
active moments. -/
theorem inequality_7 {small Act : V → Prop}
    (hlat : ∀ x, IsTough G M S X n x → small x → ¬ Act x →
      ed G {x} (family G M S X n x) + 1 ≤ ed G (family G M S X n x) (BothSet G M S X n ∪ {x})ᶜ) :
    (d+1) * ed G (BothSet G M S X n) (TT G M S X n) ≤
      (d+1) * d * ({x | IsTough G M S X n x ∧ ¬ small x}.ncard +
        {x | IsTough G M S X n x ∧ small x ∧ Act x}.ncard) +
      d * ed G (BothSet G M S X n) ((BothSet G M S X n)ᶜ \ TT G M S X n) := by
  set B := BothSet G M S X n
  set Y := Bᶜ \ TT G M S X n
  let I : Set V := {x | IsTough G M S X n x ∧ small x ∧ ¬ Act x}
  have hsum := ed_sum_family (G := G) (B := B) (C := Y) I (fun x => family G M S X n x)
    (fun x hx => H.claim_4_12 hx.1) (fun x hx y hy hxy => H.claim_4_14 hx.1 hy.1 hxy)
  rw [ed_comm, ed_sum, ncard_sum, ncard_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left d hsum) _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : IsTough G M S X n x
  swap
  · simp [TT, hx]
  have hxd : ed G {x} B ≤ d := by simpa using hd.le_left {x} B
  have hxT : x ∈ TT G M S X n := hx
  rw [ite_eq_left hxT]
  by_cases hs : small x
  · by_cases ha : Act x
    · simp only [Set.mem_ofPred_eq, hx, hs, ha, not_true, and_false, true_and, ite_true,
          ite_false, I]
      nlinarith
    · simp only [Set.mem_ofPred_eq, hx, hs, ha, not_true, not_false_eq_true, and_false, and_true,
        ite_true, ite_false, I]
      have h1 := hlat x hx hs ha
      have h2 : ed G {x} B ≤ ed G {x} (family G M S X n x) := ed_mono fun a ha b hb hab => by
        rw [Set.mem_singleton_iff] at ha; subst ha
        exact ⟨rfl, H.claim_4_11 hx hb hab⟩
      have h3 : ed G (family G M S X n x) (B ∪ {x})ᶜ ≤ ed G (family G M S X n x) Y :=
        ed_mono fun a ha b hb hab => by
          simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_singleton_iff] at hb
          exact ⟨ha, hb.1, fun hbT => hb.2 (H.cor_4_15 hx hbT ha hab.symm)⟩
      nlinarith
  · simp only [Set.mem_ofPred_eq, hx, hs, not_false_eq_true, and_false, false_and, and_true,
      ite_true, ite_false, I]
    nlinarith

end CsokaLippner
