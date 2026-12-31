/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.FirstRound
public import CsokaLippner.InnerProcess

@[expose] public section

/-!
# Families grow exponentially

Corollary 4.23, and the bound for the number of active moments of a family.
-/

namespace CsokaLippner
variable {V : Type*} [Fintype V] {G M : SimpleGraph V} {S : Set V} {X : ℕ → Set V}
  {E : ℕ → Set (V × V)} {d n i k : ℕ} {x : V} {m : ℕ → ℕ} {c₀ : ℝ}

/-- `FX_1` contains the neighbours of `x` in `B` at time `m 0`, and their partners. -/
lemma Process.FX_one (H : Process G M S X E) (ht : IsTough G M S X (m 0) x) :
    3 ≤ (FX G M S X x m 1).ncard := by
  classical
  obtain ⟨b, hb, hxb⟩ := ht.2.1
  obtain ⟨w, hw⟩ := Process.isTail_matched hb.2
  have hwB := H.bothSet_partner hb hw
  have hxB := H.tough_not_bothSet ht
  have hbx : b ≠ x := fun h => hxB (h ▸ hb)
  have hwx : w ≠ x := fun h => hxB (h ▸ hwB)
  have hnM : ¬ M.Adj x b := fun h => hwx (H.matching.2 _ _ _ hw h.symm)
  have hP := (AltReach.edge (M := M) (c := 0) (A := {x, b}) hxb
    (by simp [hnM]) (by simp) (by simp)).glue
    (AltReach.edge (M := M) (c := 0 + 1) (A := {b, w}) (H.matching.1 hw) (by simp [hw])
      (by simp) (by simp)) (by
      rintro v (rfl | rfl) (h | h)
      · exact h
      · exact absurd h.symm hwx
      · rfl
      · rfl)
  obtain ⟨p, hp, e0, e2, _⟩ := hP
  have e1 : p 1 = b := by
    have := hp.matched (i := 1) (by omega) (by omega)
    rw [show p (1+1) = w from e2] at this
    exact H.matching.2 _ _ _ this.symm hw.symm
  have hmem : ∀ v, v = b ∨ v = w → v ∈ FX G M S X x m 1 := by
    intro v hv
    refine Or.inr ?_
    have hbs : (p (2*0), p (2*0+1)) ∉ {e : V × V | e.2 ∉ BothSet G M S X (m 0)} := by
      simpa [e1] using hb
    rcases hv with rfl | rfl
    · exact ⟨hbx, w, hwx, hw, 0, le_rfl, p, hp, e0, fun r hr => by
        rw [show r = 0 by omega]; exact e0, hbs, Or.inl ⟨e1, e2⟩⟩
    · exact ⟨hwx, b, hbx, hw.symm, 0, le_rfl, p, hp, e0, fun r hr => by
        rw [show r = 0 by omega]; exact e0, hbs, Or.inr ⟨e1, e2⟩⟩
  have h3 : ({x, b, w} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨x, b, w, hbx.symm, hwx.symm, hw.ne, rfl⟩
  rw [← h3, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro v hv
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hv
  rcases hv with rfl | hv
  · exact mem_FX 1
  · exact hmem v hv

/-- `{x} ∪ FX_k` has odd cardinality. -/
lemma FX_odd (hM : IsMatching G M) (k : ℕ) : Odd (FX G M S X x m k).ncard := by
  have H' := FX_process (S := S) (X := X) (x := x) (m := m) hM
  have h : Even (FX G M S X x m k \ {x}).ncard := by
    refine even_of_matched (eraseAt_matching (x := x) hM) fun v hv => ?_
    rcases H'.reach hv.1 with h | ⟨w, hw, _⟩
    · exact absurd h hv.2
    · exact ⟨w, ⟨H'.partner hv.1 hw, hw.2.2⟩, hw⟩
  have h2 := Set.ncard_sdiff_singleton_add_one (mem_FX (G := G) (M := M) (S := S) (X := X)
    (x := x) (m := m) k) (Set.toFinite _)
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by omega⟩

lemma ncard_sdiff_FX (k : ℕ) :
    (FX G M S X x m k \ {x}).ncard + 1 = (FX G M S X x m k).ncard :=
  Set.ncard_sdiff_singleton_add_one (mem_FX k) (Set.toFinite _)

lemma Process.family_even (H : Process G M S X E) (ht : IsTough G M S X n x) :
    Even (family G M S X n x).ncard := even_of_matched H.matching fun v hv => by
  obtain ⟨w, hw⟩ := Process.isTail_matched (H.claim_4_12 ht hv).2
  exact ⟨w, H.family_partner hv hw, hw⟩

/-- **Corollary 4.23**, with the constants that Theorem 4.4 gives. -/
theorem Process.cor_4_23 (hc₀ : 0 < c₀) (hd : 3 ≤ d) (hN : Even (Fintype.card V))
    (hreg : IsRegular G d) (hadm : IsAdmissible G d) (hexp : IsExpander G c₀)
    (H : Process G M S X E)
    (hc : Counter G M S X d x n m i) (ht : IsTough G M S X n x)
    (hF : 2 * (family G M S X n x).ncard < Fintype.card V) :
    familyBound c₀ d i ≤ (FX G M S X x m i \ {x}).ncard ∧
    (FX G M S X x m i \ {x}).ncard ≤ (family G M S X n x).ncard := by
  classical
  have hsub := H.claim_4_21 hc ht
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨?_, hle⟩
  have hL := hc.life
  have H' := FX_process (S := S) (X := X) (x := x) (m := m) H.matching
  have hsize : ∀ k ≤ i, 2 * (FX G M S X x m k).ncard ≤ Fintype.card V := by
    intro k hk
    have h1 := Set.ncard_le_ncard (H'.mono hk) (Set.toFinite _)
    have h2 := ncard_sdiff_FX (G := G) (M := M) (S := S) (X := X) (x := x) (m := m) i
    obtain ⟨a, ha⟩ := H.family_even ht
    obtain ⟨b, hb⟩ := hN
    omega
  have hthree : ∀ k, 1 ≤ k → 3 ≤ (FX G M S X x m k).ncard := fun k hk =>
    (H.FX_one hL.tough).trans (Set.ncard_le_ncard (H'.mono hk) (Set.toFinite _))
  have hfb : ∀ k < i, forbiddenEdges G (FX G M S X x m k)
      {e | e.2 ∉ BothSet G M S X (m k)} ≤ d := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | h
    · have h1 := allowed_add_forbidden (G := G) (FX G M S X x m 0) {e | e.2 ∉ BothSet G M S X (m 0)}
      have h2 := hreg.le_left {x} {x}ᶜ
      rw [Set.ncard_singleton] at h2
      change _ = ed G {x} {x}ᶜ at h1
      omega
    · exact hL.le k h hk
  have hnf : ∀ k < i, ed G (FX G M S X x m k) (FX G M S X x m k)ᶜ ≤
      (d+1) * allowedEdges G (FX G M S X x m k) {e | e.2 ∉ BothSet G M S X (m k)} := by
    intro k hk
    have h1 := allowed_add_forbidden (G := G) (FX G M S X x m k) {e | e.2 ∉ BothSet G M S X (m k)}
    have h2 := hfb k hk
    rcases Nat.eq_zero_or_pos k with rfl | h
    · have h3 : 1 ≤ allowedEdges G (FX G M S X x m 0) {e | e.2 ∉ BothSet G M S X (m 0)} := by
        obtain ⟨b, hb, hxb⟩ := hL.tough.2.1
        refine Finset.card_pos.2 ⟨(x, b), ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨rfl, fun h => hxb.ne (Eq.symm h), hxb⟩, fun h => h hb⟩
      nlinarith
    · have h3 := hadm _ (FX_odd (G := G) (S := S) (X := X) (x := x) (m := m) H.matching k)
        (hthree k h) (by have := hsize k hk.le; have := hthree k h; omega)
      have h4 : ∀ a b t : ℕ, a + b = t → b ≤ d → d + 1 ≤ t → t ≤ (d+1) * a := by
        intro a b t e1 e2 e3
        obtain ⟨r, rfl⟩ : ∃ r, a = r + 1 := ⟨a-1, by omega⟩
        nlinarith
      exact h4 _ _ _ h1 h2 h3
  have hB := Process.growth (n := i) hc₀ hd hreg hadm hexp H' (fun k hk => hsize k hk.le)
    (fun k hk u hu v hv huv hE => by
      have hvB : v ∈ BothSet G M S X (m k) := by simpa using hE
      obtain ⟨w, hw⟩ := Process.isTail_matched hvB.2
      have hx := H.tough_not_bothSet (hL.isTough_at H ht hk hc.le).1
      exact ⟨w, hw, fun h => hx (h ▸ hvB), fun h => hx (h ▸ H.bothSet_partner hvB hw)⟩)
    hfb hnf
  have h1 := ncard_sdiff_FX (G := G) (M := M) (S := S) (X := X) (x := x) (m := m) i
  have h2 := hthree i hc.one_le
  have h1' : ((FX G M S X x m i \ {x}).ncard : ℝ) + 1 = (FX G M S X x m i).ncard := by
    exact_mod_cast h1
  have h2' : (3:ℝ) ≤ (FX G M S X x m i).ncard := by exact_mod_cast h2
  have h3 : 0 ≤ familyBound c₀ d i := by unfold familyBound; positivity
  linarith

open Classical in
/-- The bound of `f_n(x)` after Definition 4.24: if the counter is at most `I` at all active moments
with the property `Q`, then at most `I (I + 1)` moments `r < n` are active and have this
property. -/
theorem active_count (Q : ℕ → Prop) (I : ℕ)
    (hI : ∀ r < n, Q r → ∀ m i, Counter G M S X d x r m i → i ≤ I) :
    ((Finset.range n).filter fun r => Active G M S X d x r ∧ Q r).card ≤ I * (I+1) := by
  classical
  set T := (Finset.range n).filter fun r => Active G M S X d x r ∧ Q r with hT
  have hT' : ∀ r ∈ T, ∃ i, 1 ≤ i ∧ i ≤ I ∧ ∃ m, Counter G M S X d x r m i ∧
      ∃ j, stageStart m i ≤ j ∧ j ≤ r ∧ leavingEdges G M S X (FX G M S X x m i) j ≤ d := by
    intro r hr
    simp only [hT, Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hr1, ⟨m, i, hc, hj⟩, hr3⟩ := hr
    exact ⟨i, hc.one_le, hI r hr1 hr3 m i hc, m, hc, hj⟩
  choose! f hf using hT'
  have h1 : T.card ≤ ∑ i ∈ Finset.range (I+1), 2*i := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.range (I+1)) (fun r hr => by
      have := (hf r hr).2.1
      simp only [Finset.coe_range, Set.mem_Iio]; omega)]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (T.filter fun r => f r = i).eq_empty_or_nonempty with h | h
    · simp [h]
    · obtain ⟨r0, h0, hmin⟩ : ∃ r0 ∈ T.filter fun r => f r = i,
          ∀ r ∈ T.filter fun r => f r = i, r0 ≤ r :=
        ⟨_, Finset.min'_mem _ h, fun r hr => Finset.min'_le _ r hr⟩
      have hs : (T.filter fun r => f r = i) ⊆ Finset.Ico r0 (r0 + 2*i) := by
        intro r hr
        have hr0 := hmin r hr
        rw [Finset.mem_filter] at h0 hr
        obtain ⟨a1, _, m, a2, j, a3, a4, a5⟩ := hf r0 h0.1
        obtain ⟨_, _, m', b2, _⟩ := hf r hr.1
        rw [h0.2] at a1 a2 a3 a5
        rw [hr.2] at b2
        have eq : ∀ k < i, m k = m' k := fun k hk => a2.life.unique b2.life k hk hk
        rw [stageStart_congr eq a1] at a3
        rw [FX_congr i eq] at a5
        have := b2.lt j a3 a5
        rw [Finset.mem_Ico]; omega
      calc _ ≤ _ := Finset.card_le_card hs
        _ = 2*i := by simp
  rw [← Finset.mul_sum] at h1
  have h2 := Finset.sum_range_id_mul_two (I+1)
  simp only [Nat.add_sub_cancel] at h2
  nlinarith

end CsokaLippner
