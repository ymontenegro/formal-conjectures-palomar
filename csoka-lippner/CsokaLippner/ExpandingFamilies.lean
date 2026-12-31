/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.Families

@[expose] public section

/-!
# Expanding families

Lemma 4.5, Claim 4.16, and the bound of Corollary 4.18 for the number of moments at which a small
family is expanding.
-/

namespace CsokaLippner
variable {V : Type*} {G M : SimpleGraph V} {S : Set V} {X : ℕ → Set V} {E : ℕ → Set (V × V)}
  {n k l c : ℕ} {x y z w s u v : V} {A : Set V}

lemma AltReach.length_lt [Finite V] (h : AltReach G M c A x y l) : l + 1 ≤ A.ncard := by
  obtain ⟨p, h1, _, _, h4⟩ := h
  have : (p '' (Finset.range (l+1) : Set ℕ)).ncard = l + 1 := by
    rw [Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact h1.1 a (by omega) b (by omega) hab
  rw [← this]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨i, hi, rfl⟩
  simp only [Finset.coe_range, Set.mem_Iio] at hi
  exact h4 i (by omega)

namespace Process
variable (H : Process G M S X E)
include H

/-- **Lemma 4.5**, for any `S`. The augmenting path of the article is the case in which one of the
vertices belongs to `S`. -/
theorem lemma_4_5 (hu : u ∈ TailSet G M S X n) (hy : y ∈ TailSet G M S X n) (huy : G.Adj u y) :
    IsHead G M S X (n+1) u ∨ IsHead G M S X (n+1) y := by
  wlog hle : ell G M S X n u ≤ ell G M S X n y generalizing u y
  · exact (this hy hu huy.symm (by omega)).symm
  right
  have hnM : ¬ M.Adj u y := by
    intro h
    rcases hu with hu | hu
    · exact H.free u hu y h
    · rcases hy with hy | hy
      · exact H.free y hy u h.symm
      · exact hy.2 (H.isTail_partner hu.1 h)
  obtain ⟨h1, h2, s, hs, p, hp, e0, e1, hpX⟩ := H.ell_spec hu
  have hyp : ∀ j ≤ ell G M S X n u, p j ≠ y := by
    intro j hj h
    have hP : AltReach G M 0 (X n) s y j := by
      have := hp.seg (i := 0) (j := j) (by omega) hj (fun t _ _ => hpX t (by omega))
      rwa [e0, h] at this
    rcases Nat.mod_two_eq_zero_or_one j with h3 | h3
    · have := ell_le h3 hs hP
      have hj' : j = ell G M S X n u := by omega
      rw [hj', e1] at h
      exact huy.ne h
    · rcases hy with hy | hy
      · have : ell G M S X n y ≤ 0 := ell_le rfl hy
          ⟨fun _ => y, ⟨by intros; omega, by intros; omega⟩, rfl, rfl, fun _ _ => H.S_sub n hy⟩
        omega
      · exact hy.2 ⟨j, by omega, h3, s, hs, hP⟩
  have hP : AltReach G M 0 (X n ∩ {v | v ≠ y}) s u (ell G M S X n u) :=
    ⟨p, hp, e0, e1, fun i hi => ⟨hpX i hi, hyp i hi⟩⟩
  have e := AltReach.edge (M := M) (c := 0 + ell G M S X n u) (A := {u, y}) huy
    (by simp only [hnM, false_iff]; omega) (by simp) (by simp)
  refine ⟨_, by omega, by omega, s, hs, (hP.glue e ?_).mono ?_⟩
  · rintro v ⟨_, hv⟩ (rfl | rfl)
    · rfl
    · exact absurd rfl hv
  · refine Set.Subset.trans ?_ (H.mono_succ n)
    rintro v (h | rfl | rfl)
    · exact h.1
    · exact H.tailSet_sub hu
    · exact H.tailSet_sub hy

lemma tough_between (hx : IsTough G M S X n x) (hk : IsTough G M S X k x) {j : ℕ} (h1 : n ≤ j)
    (h2 : j ≤ k) : IsTough G M S X j x := by
  have h3 : ¬ IsHead G M S X (j+1) x := fun h => hk.2.2 (H.isHead_mono (by omega) h)
  obtain ⟨b, hb, hxb⟩ := hx.2.1
  exact ⟨IsTough.tailSet_mono H hx.1 h1 (fun h => h3 (H.isHead_mono (by omega) h)),
    ⟨b, H.bothSet_mono h1 hb, hxb⟩, h3⟩

variable [Finite V]

omit H in
lemma even_path_le {e : ℕ} (h : AltReach G M 0 (family G M S X n x ∪ {x}) x z e) :
    e ≤ (family G M S X n x).ncard := by
  have := h.length_lt
  have h2 := Set.ncard_union_le (family G M S X n x) {x}
  rw [Set.ncard_singleton] at h2
  omega

/-- **Claim 4.16**, with the size of the family instead of the constant `c₁`. -/
theorem claim_4_16 (hx : IsTough G M S X n x)
    (hx' : IsTough G M S X (n + (family G M S X n x).ncard) x) (hv : v ∈ family G M S X n x)
    (hw : w ∈ BothSet G M S X n) (hwF : w ∉ family G M S X n x) (hvw : G.Adj v w) :
    w ∈ family G M S X (n + (family G M S X n x).ncard) x := by
  classical
  have hD := IsDescendent.sub_family (G := G) (M := M) (S := S) (X := X) n x
  have hnM : ¬ M.Adj v w := fun h => hwF (H.family_partner hv h)
  have hwx : w ≠ x := by rintro rfl; exact H.tough_not_bothSet hx hw
  obtain ⟨ov, ev, k1, k2, k3, k4, k5⟩ := hD.2 v hv
  have hev := even_path_le k4
  obtain ⟨l, h1, h2, h3, s, hs, p, hp, rfl, e1, hpX⟩ := hw.2
  -- From `x` to `v`, and then to `w`.
  have hxw : AltReach G M 0 ((family G M S X n x ∪ {x}) ∪ {v, w}) x w (ev + 1) := by
    refine k4.glue (AltReach.edge (M := M) hvw (by simp only [hnM, false_iff]; omega)
      (by simp) (by simp)) ?_
    rintro u hu (rfl | rfl)
    · rfl
    · exact absurd hu (by simp [hwF, hwx])
  by_cases hxp : ∃ r ≤ l, p r = x
  · obtain ⟨r, hr, hrx⟩ := hxp
    have hP0 : AltReach G M 0 (X n) (p 0) x r := hrx ▸
      (hp.seg (i := 0) (j := r) (by omega) hr (fun t _ _ => hpX t (by omega)))
    have hr2 : r % 2 = 0 := by
      by_contra h
      exact tough_not_isHead H hx ⟨r, by omega, by omega, _, hs, hP0⟩
    have hell := ell_le hr2 hs hP0
    -- The last position of `p` in the family or at `x`.
    have hlast : ∃ r', r ≤ r' ∧ r' < l ∧ p r' ∈ family G M S X n x ∪ {x} ∧
        ∀ t, r' < t → t ≤ l → p t ∉ family G M S X n x ∪ {x} := by
      let Q : ℕ → Prop := fun t => p t ∈ family G M S X n x ∪ {x}
      have hQ : Q r := Or.inr hrx
      have hs := Nat.findGreatest_spec (P := Q) hr hQ
      have hle := Nat.findGreatest_le (P := Q) l
      refine ⟨Nat.findGreatest Q l, Nat.le_findGreatest hr hQ, ?_, hs,
        fun t ht ht' h => absurd (Nat.le_findGreatest (P := Q) ht' h) (by omega)⟩
      refine lt_of_le_of_ne hle fun h => ?_
      rw [h] at hs
      change p l ∈ _ at hs
      rw [e1] at hs
      exact hs.elim hwF hwx
    obtain ⟨r', hr', hr'l, hr'F, hafter⟩ := hlast
    have hr'2 : r' % 2 = 0 := by
      by_contra h
      rcases hr'F with h4 | h4
      · exact hafter (r'+1) (by omega) (by omega)
          (Or.inl (H.family_partner h4 (hp.matched (by omega) (by omega))))
      · have := hp.1 r hr r' (by omega) (hrx.trans h4.symm)
        omega
    have hxr' : ∃ e, e % 2 = 0 ∧ e ≤ (family G M S X n x).ncard ∧
        AltReach G M 0 (family G M S X n x ∪ {x}) x (p r') e := by
      rcases hr'F with h4 | h4
      · obtain ⟨_, e, _, m2, _, m4, _⟩ := hD.2 _ h4
        exact ⟨e, m2, even_path_le m4, m4⟩
      · rw [Set.mem_singleton_iff] at h4
        rw [h4]
        exact ⟨0, rfl, by omega, fun _ => x, ⟨by intros; omega, by intros; omega⟩, rfl, rfl,
          fun _ _ => Or.inr rfl⟩
    obtain ⟨e', m1, m2, m3⟩ := hxr'
    have hellk := H.ell_mono hx.1 (Nat.le_add_right n (family G M S X n x).ncard)
    set σ := (family G M S X n x).ncard with hσ
    refine ⟨family G M S X n x ∪ {v | ∃ t, r' < t ∧ t ≤ l ∧ v = p t}, ⟨?_, ?_⟩,
      Or.inr ⟨l, hr'l, le_rfl, e1.symm⟩⟩
    · rintro u (hu | ⟨t, _, ht, rfl⟩)
      · exact H.mono (by omega) (hD.1 hu)
      · exact H.mono (by omega) (hpX t ht)
    rintro u (hu | ⟨t, ht1, ht2, rfl⟩)
    · obtain ⟨o, e, n1, n2, n3, n4, n5⟩ := (IsDescendent.up H hD hx.1 (Nat.le_add_right n σ)).2 u hu
      have hs : family G M S X n x ∪ {x} ⊆
          family G M S X n x ∪ {v | ∃ t, r' < t ∧ t ≤ l ∧ v = p t} ∪ {x} :=
        Set.union_subset_union_left _ Set.subset_union_left
      exact ⟨o, e, n1, n2, n3.mono hs, n4.mono hs, n5⟩
    · have F := m3.glue (B := {v | ∃ u, r' ≤ u ∧ u ≤ t ∧ v = p u})
        ((hp.seg (A := {v | ∃ u, r' ≤ u ∧ u ≤ t ∧ v = p u}) (i := r') (j := t) (by omega) ht2
            (fun u h h' => ⟨u, h, h', rfl⟩)).congr
          (by omega)) (by
          rintro v hv ⟨u, h4, h5, rfl⟩
          rcases Nat.lt_or_ge r' u with h6 | h6
          · exact absurd hv (hafter u h6 (by omega))
          · rw [show u = r' by omega])
      have B := hxw.glue (B := {v | ∃ u, t ≤ u ∧ u ≤ l ∧ v = p u}) (z := p t) (l' := l - t) (by
          have := hp.segRev (A := {v | ∃ u, t ≤ u ∧ u ≤ l ∧ v = p u}) (i := t) (j := l) ht2 le_rfl
            (fun u h h' => ⟨u, h, h', rfl⟩)
          rw [e1] at this
          exact this.congr (by omega)) (by
          rintro v' hv' ⟨u, h4, h5, rfl⟩
          rcases hv' with hv' | hv' | hv'
          · exact absurd hv' (hafter u (by omega) h5)
          · exact absurd (Or.inl (hv' ▸ hv)) (hafter u (by omega) h5)
          · exact hv')
      have F' := F.mono (B := family G M S X n x ∪ {v | ∃ t, r' < t ∧ t ≤ l ∧ v = p t} ∪ {x}) (by
        rintro v' ((h | h) | ⟨u, h4, h5, rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · rcases Nat.lt_or_ge r' u with h6 | h6
          · exact Or.inl (Or.inr ⟨u, h6, by omega, rfl⟩)
          · rw [show u = r' by omega]
            exact hr'F.imp Or.inl id)
      have B' := B.mono (B := family G M S X n x ∪ {v | ∃ t, r' < t ∧ t ≤ l ∧ v = p t} ∪ {x}) (by
        rintro v' (((h | h) | h | h) | ⟨u, h4, h5, rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inl (h ▸ hv))
        · exact Or.inl (Or.inr ⟨l, hr'l, le_rfl, h.trans e1.symm⟩)
        · exact Or.inl (Or.inr ⟨u, by omega, h5, rfl⟩))
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · exact ⟨_, _, by omega, by omega, B', F', by omega⟩
      · exact ⟨_, _, by omega, by omega, F', B', by omega⟩
  · push Not at hxp
    exfalso
    have hFX : family G M S X n x ∪ {x} ⊆ X n :=
      Set.union_subset hD.1 (by simpa using H.tailSet_sub hx.1)
    by_cases hF : ∃ j ≤ l, p j ∈ family G M S X n x
    · obtain ⟨j, hj, hjF⟩ := hF
      obtain ⟨i, e, z, m1, m2, m3, m4, m5, m6⟩ :=
        H.entry_path hx.1 hp hs hpX hj hjF (fun t ht => hxp t (by omega))
      have := even_path_le m5
      exact hx'.2.2 ⟨_, by omega, by omega, _, hs, m6.mono (H.mono (by omega))⟩
    · push Not at hF
      have hP : AltReach G M 0 (X n ∩ {v | v ∉ family G M S X n x ∪ {x}}) (p 0) w l :=
        ⟨p, hp, rfl, e1, fun i hi => ⟨hpX i hi, by simp [hF i hi, hxp i hi]⟩⟩
      have hQ := hP.glue (hxw.rev.congr (by omega)) (by
        rintro u ⟨_, hu⟩ (h | h | h)
        · exact absurd h hu
        · exact absurd (Or.inl (h ▸ hv)) hu
        · exact h)
      refine hx'.2.2 ⟨_, by omega, by omega, _, hs, hQ.mono ?_⟩
      refine Set.Subset.trans ?_ (H.mono (show n ≤ _ by omega))
      rintro u (h | h | h | h)
      · exact h.1
      · exact hFX h
      · exact h ▸ hD.1 hv
      · exact h ▸ bothSet_sub hw

end Process

/-- **Definition 4.17**: a tough vertex whose family has fewer than `K` vertices and is
expanding. -/
def Expanding (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V) (K n : ℕ) (x : V) : Prop :=
  IsTough G M S X n x ∧ (family G M S X n x).ncard < K ∧
    ∃ v ∈ family G M S X n x, ∃ w ∈ BothSet G M S X n, w ∉ family G M S X n x ∧ G.Adj v w

open Classical in
/-- The number `e_n(x)` of Definition 4.17. -/
noncomputable def eCount (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V) (K n : ℕ) (x : V) : ℕ :=
  ((Finset.range n).filter fun m => Expanding G M S X K m x).card

/-- **Corollary 4.18**, in the form `2 e_n(x) ≤ K (K - 1)`. -/
theorem Process.cor_4_18 [Finite V] (H : Process G M S X E) (K n : ℕ) (x : V) :
    2 * eCount G M S X K n x ≤ K * (K - 1) := by
  classical
  have key : eCount G M S X K n x ≤ ∑ σ ∈ Finset.range K, σ := by
    unfold eCount
    rw [Finset.card_eq_sum_card_fiberwise (f := fun m => (family G M S X m x).ncard)
      (t := Finset.range K) (fun m hm => by
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hm
        simpa using hm.2.2.1)]
    refine Finset.sum_le_sum fun σ _ => ?_
    set T := ((Finset.range n).filter fun m => Expanding G M S X K m x).filter
      (fun m => (family G M S X m x).ncard = σ) with hT
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h]
    · obtain ⟨m0, h0, hmin⟩ : ∃ m0 ∈ T, ∀ m ∈ T, m0 ≤ m :=
        ⟨T.min' h, T.min'_mem h, fun m hm => T.min'_le m hm⟩
      have h0' : Expanding G M S X K m0 x ∧ (family G M S X m0 x).ncard = σ := by
        simp only [hT, Finset.mem_filter] at h0; exact ⟨h0.1.2, h0.2⟩
      have : T ⊆ Finset.Ico m0 (m0 + σ) := by
        intro m hm
        have hm0 : m0 ≤ m := hmin m hm
        have hm' : Expanding G M S X K m x ∧ (family G M S X m x).ncard = σ := by
          simp only [hT, Finset.mem_filter] at hm; exact ⟨hm.1.2, hm.2⟩
        rw [Finset.mem_Ico]
        refine ⟨hm0, ?_⟩
        by_contra hge
        obtain ⟨⟨ht, _, v, hv, w, hw, hwF, hvw⟩, hσ⟩ := h0'
        have ht1 := H.tough_between ht hm'.1.1 (j := m0 + (family G M S X m0 x).ncard) (by omega)
            (by omega)
        have h1 := H.claim_4_16 ht ht1 hv hw hwF hvw
        have h2 := H.family_mono ht1.1 (show _ ≤ m by omega) h1
        have h3 := H.family_mono ht.1 hm0
        have : (family G M S X m0 x).ncard < (family G M S X m x).ncard :=
          Set.ncard_lt_ncard ⟨h3, fun h => hwF (h h2)⟩ (Set.toFinite _)
        omega
      calc T.card ≤ _ := Finset.card_le_card this
        _ = σ := by simp
  have := Finset.sum_range_id_mul_two K
  omega

end CsokaLippner
