/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.Families

@[expose] public section

/-!
# Adding a path to a family

The inductive step of Claim 4.21. It uses the splicing lemma both when the path from the free
vertices passes through the tough vertex and when it avoids it.
-/

namespace CsokaLippner
variable {V : Type*} {G M : SimpleGraph V} {S : Set V} {X : ℕ → Set V} {E : ℕ → Set (V × V)}

/-- **The inductive step of Claim 4.21.** Let `x` be tough at the times `m` and `m + 2k`, and let
`p` be an even alternating path from `x`, of length `2(j+1) ≤ 2k+2`, whose interior is in the family
of `x` and whose last edge `vw` is in `B_m`. Then `v` and `w` are in the family of `x` at time
`m + 2k`. -/
theorem Process.mem_family_of_path (H : Process G M S X E) {m k j : ℕ} {x : V}
    (hx : IsTough G M S X m x)
    (hx' : IsTough G M S X (m + 2*k) x) (hj : j ≤ k) {p : ℕ → V} (hp : IsAltPath G M 0 p (2*(j+1)))
    (hp0 : p 0 = x) (hpF : ∀ i, 1 ≤ i → i ≤ 2*j → p i ∈ family G M S X m x)
    (hv : p (2*j+1) ∈ BothSet G M S X m) :
    p (2*j+1) ∈ family G M S X (m + 2*k) x ∧ p (2*j+2) ∈ family G M S X (m + 2*k) x := by
  have hD := IsDescendent.sub_family (G := G) (M := M) (S := S) (X := X) m x
  have hxX := H.tailSet_sub hx.1
  have hell := H.ell_mono hx.1 (Nat.le_add_right m (2*k))
  have hvw : M.Adj (p (2*j+1)) (p (2*j+2)) := hp.matched (by omega) (by omega)
  have hpX : ∀ i ≤ 2*(j+1), p i ∈ X m := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, hp0]; exact hxX
    rcases Nat.lt_or_ge (2*j) i with h' | h'
    · rcases (show i = 2*j+1 ∨ i = 2*j+2 by omega) with rfl | rfl
      · exact Process.bothSet_sub hv
      · exact H.partner (Process.bothSet_sub hv) hvw
    · exact hD.1 (hpF i h h')
  obtain ⟨L, h1, h2, h3, s, hs, q, hq, rfl, e1, hqX⟩ := hv.2
  -- The last edge of `q` is `wv`.
  have hqw : q (L-1) = p (2*j+2) := by
    have := hq.matched (i := L-1) (by omega) (by omega)
    rw [show L-1+1 = L by omega, e1] at this
    exact H.matching.2 _ _ _ this.symm hvw
  -- It is enough to find a set `U` that can be added to the family.
  suffices hU : ∃ U : Set V, U ⊆ X m ∧ p (2*j+1) ∈ U ∧ p (2*j+2) ∈ U ∧ ∀ z ∈ U, ∃ d e,
      d % 2 = 1 ∧ e % 2 = 0 ∧ AltReach G M 0 ({v | ∃ i ≤ 2*(j+1), v = p i} ∪ U) x z d ∧
      AltReach G M 0 ({v | ∃ i ≤ 2*(j+1), v = p i} ∪ U) x z e ∧
      d + e + ell G M S X m x ≤ 2*m + 4*k + 1 by
    obtain ⟨U, hUX, hvU, hwU, hU⟩ := hU
    have hsub : {v | ∃ i ≤ 2*(j+1), v = p i} ∪ U ⊆ family G M S X m x ∪ U ∪ {x} := by
      rintro u (⟨i, hi, rfl⟩ | hu)
      · rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, hp0]; exact Or.inr rfl
        rcases Nat.lt_or_ge (2*j) i with h' | h'
        · rcases (show i = 2*j+1 ∨ i = 2*j+2 by omega) with rfl | rfl
          · exact Or.inl (Or.inr hvU)
          · exact Or.inl (Or.inr hwU)
        · exact Or.inl (Or.inl (hpF i h h'))
      · exact Or.inl (Or.inr hu)
    have hDU : IsDescendent G M S X (m + 2*k) x (family G M S X m x ∪ U) := by
      refine ⟨Set.union_subset (hD.1.trans (H.mono (by omega))) (hUX.trans (H.mono (by omega))), ?_⟩
      rintro z (hz | hz)
      · obtain ⟨o, e, n1, n2, n3, n4, n5⟩ := (Process.IsDescendent.up H hD hx.1
            (Nat.le_add_right m (2*k))).2 z hz
        have hs : family G M S X m x ∪ {x} ⊆ family G M S X m x ∪ U ∪ {x} :=
          Set.union_subset_union_left _ Set.subset_union_left
        exact ⟨o, e, n1, n2, n3.mono hs, n4.mono hs, n5⟩
      · obtain ⟨d, e, n1, n2, n3, n4, n5⟩ := hU z hz
        exact ⟨d, e, n1, n2, n3.mono hsub, n4.mono hsub, by omega⟩
    exact ⟨⟨_, hDU, Or.inr hvU⟩, ⟨_, hDU, Or.inr hwU⟩⟩
  by_cases hxq : ∃ r ≤ L, q r = x
  · -- First case: `q` passes through `x`.
    obtain ⟨r, hr, hrx⟩ := hxq
    have hP0 : AltReach G M 0 (X m) (q 0) x r := hrx ▸
      (hq.seg (i := 0) (j := r) (by omega) hr (fun t _ _ => hqX t (by omega)))
    have hr2 : r % 2 = 0 := by
      by_contra h
      exact Process.tough_not_isHead H hx ⟨r, by omega, by omega, _, hs, hP0⟩
    have hellr := Process.ell_le hr2 hs hP0
    have hrL : r ≠ L := by
      rintro rfl
      have := hp.1 0 (by omega) (2*j+1) (by omega) (hp0.trans (hrx.symm.trans e1))
      omega
    obtain ⟨l, hl⟩ : ∃ l, L = r + 2*l := ⟨(L-r)/2, by omega⟩
    have hq' : IsAltPath G M 0 (fun t => q (r + t)) (2*l) := by
      refine ⟨fun a ha b hb hab => ?_, fun a ha => ?_⟩
      · have := hq.1 (r+a) (by omega) (r+b) (by omega) hab; omega
      · have := hq.2 (r+a) (by omega)
        exact ⟨this.1, this.2.trans (by omega)⟩
    obtain ⟨U, hUq, hwU, hvU, -, hU⟩ := lemma_4_22 H.matching (m := j+1) (l := l) (by omega)
      (by omega) hp hq' (by simpa [hp0] using hrx.symm)
      (by simp only [← hl, e1]; congr 1)
      (by rw [show r + (2*l-1) = L-1 by omega, hqw]; congr 1)
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := hUq hz
      exact hqX _ (by omega)
    · rwa [← hl, e1] at hvU
    · rwa [show r + (2*l-1) = L-1 by omega, hqw] at hwU
    · intro z hz
      obtain ⟨d, e, n1, n2, n3, n4, n5⟩ := hU z hz
      rw [Set.union_comm, hp0] at n3 n4
      exact ⟨d, e, n1, n2, n3, n4, by omega⟩
  · -- Second case: `q` avoids `x`.
    push Not at hxq
    obtain ⟨l, rfl⟩ : ∃ l, L = 2*l := ⟨L/2, by omega⟩
    have hq0 : ∀ i ≤ 2*(j+1), q 0 ≠ p i := by
      intro i hi h
      rcases Nat.eq_zero_or_pos i with h' | h'
      · rw [h', hp0] at h; exact hxq 0 (by omega) h
      · rcases Nat.mod_two_eq_zero_or_one i with h4 | h4
        · have := hp.matched (i := i-1) (by omega) (by omega)
          rw [show i-1+1 = i by omega, ← h] at this
          exact H.free _ hs _ this.symm
        · have := hp.matched (i := i) (by omega) (by omega)
          rw [← h] at this
          exact H.free _ hs _ this
    rcases splicing H.matching (m := j+1) (l := l) (by omega) (by omega) hp hq
      (by rw [e1]; congr 1) (by rw [hqw]; congr 1)
      (Or.inr ⟨fun t ht h => hxq t ht (h.symm.trans hp0), hq0⟩) with
      ⟨a, b, ha, hb, hab, hab0, hU⟩ | ⟨L', n1, n2, n3⟩
    · -- The paths can be spliced.
      have hb0 : b ≠ 0 := by
        rintro rfl
        exact hxq (2*a) (by omega) (by rw [← hab]; exact hp0)
      have hin : q (2*a) ∈ family G M S X m x := hab ▸ hpF (2*b) (by omega) (by omega)
      have hlate := H.entry hx hq hs hqX (show 2*a ≤ 2*l by omega) hin
        (fun t ht => hxq t (by omega))
      refine ⟨{v | ∃ r, 2*a < r ∧ r ≤ 2*l ∧ v = q r}, ?_, ⟨2*l, by omega, le_rfl, e1.symm⟩,
        ⟨2*l-1, by omega, by omega, hqw.symm⟩, ?_⟩
      · rintro _ ⟨r, _, hr, rfl⟩; exact hqX r hr
      · rintro _ ⟨r, hr1, hr2, rfl⟩
        obtain ⟨d, e, n1, n2, n3, n4, n5⟩ := hU r hr1 hr2
        rw [hp0] at n3 n4
        exact ⟨d, e, n1, n2, n3, n4, by omega⟩
    · -- Otherwise there is an odd path from `S` to `x`, and `x` is not tough.
      exfalso
      rw [hp0] at n3
      refine hx'.2.2 ⟨L', by omega, n1, _, hs, n3.mono ?_⟩
      refine Set.Subset.trans ?_ (H.mono (show m ≤ _ by omega))
      rintro u (⟨t, ht, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact hqX t ht
      · exact hpX i hi

end CsokaLippner
