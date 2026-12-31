/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Alternating paths

Alternating paths as functions on the natural numbers, their segments and concatenations, the
splicing lemma that corrects the proof of Lemma 4.22, and Lemma 4.13.
-/

namespace CsokaLippner
variable {V : Type*}

/-- `M` is a matching of `G`. -/
def IsMatching (G M : SimpleGraph V) : Prop :=
  M ≤ G ∧ ∀ v x y, M.Adj v x → M.Adj v y → x = y

/-- `p 0, …, p l` is a simple path of `G`, and its `i`-th edge is in `M` if and only if `i + c` is
odd. For `c = 0` this is an alternating path in the sense of Section 4.2: its first edge is not in
`M`. -/
def IsAltPath (G M : SimpleGraph V) (c : ℕ) (p : ℕ → V) (l : ℕ) : Prop :=
  (∀ i ≤ l, ∀ j ≤ l, p i = p j → i = j) ∧
  ∀ i < l, G.Adj (p i) (p (i+1)) ∧ (M.Adj (p i) (p (i+1)) ↔ (i + c) % 2 = 1)

/-- There is an alternating path from `x` to `y`, of length `l`, contained in `A`. -/
def AltReach (G M : SimpleGraph V) (c : ℕ) (A : Set V) (x y : V) (l : ℕ) : Prop :=
  ∃ p, IsAltPath G M c p l ∧ p 0 = x ∧ p l = y ∧ ∀ i ≤ l, p i ∈ A

variable {G M : SimpleGraph V} {c c' l l' : ℕ} {p q : ℕ → V} {A B : Set V} {x y z : V}

lemma AltReach.mono (h : AltReach G M c A x y l) (hAB : A ⊆ B) : AltReach G M c B x y l := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  exact ⟨p, h1, h2, h3, fun i hi => hAB (h4 i hi)⟩

lemma IsAltPath.congr (h : IsAltPath G M c p l) (hc : c % 2 = c' % 2) : IsAltPath G M c' p l :=
  ⟨h.1, fun i hi => ⟨(h.2 i hi).1, (h.2 i hi).2.trans (by omega)⟩⟩

lemma AltReach.congr (h : AltReach G M c A x y l) (hc : c % 2 = c' % 2) :
    AltReach G M c' A x y l := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p, h1.congr hc, h2⟩

/-- A segment of an alternating path, read forwards. -/
lemma IsAltPath.seg (h : IsAltPath G M c p l) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ l)
    (hA : ∀ t, i ≤ t → t ≤ j → p t ∈ A) : AltReach G M (c + i) A (p i) (p j) (j - i) := by
  refine ⟨fun t => p (i + t), ⟨?_, ?_⟩, by simp, by simp [Nat.add_sub_cancel' hij], ?_⟩
  · intro a ha b hb hab
    have := h.1 (i+a) (by omega) (i+b) (by omega) hab
    omega
  · intro a ha
    have := h.2 (i+a) (by omega)
    refine ⟨this.1, this.2.trans (by omega)⟩
  · intro t ht
    exact hA _ (by omega) (by omega)

lemma AltReach.rev (h : AltReach G M c A x y l) : AltReach G M (c + l + 1) A y x l := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  refine ⟨fun t => p (l - t), ⟨?_, ?_⟩, by simpa using h3, by simpa using h2, ?_⟩
  · intro a ha b hb hab
    have := h1.1 (l-a) (by omega) (l-b) (by omega) hab
    omega
  · intro a ha
    have h5 := h1.2 (l-(a+1)) (by omega)
    have e : l - (a+1) + 1 = l - a := by omega
    rw [e] at h5
    exact ⟨h5.1.symm, (M.adj_comm _ _).trans (h5.2.trans (by omega))⟩
  · intro t ht
    exact h4 _ (by omega)

/-- A segment of an alternating path, read backwards. -/
lemma IsAltPath.segRev (h : IsAltPath G M c p l) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ l)
    (hA : ∀ t, i ≤ t → t ≤ j → p t ∈ A) : AltReach G M (c + j + 1) A (p j) (p i) (j - i) :=
  (h.seg hij hj hA).rev.congr (by omega)

lemma AltReach.glue (h : AltReach G M c A x y l) (h' : AltReach G M (c + l) B y z l')
    (hd : ∀ v, v ∈ A → v ∈ B → v = y) : AltReach G M c (A ∪ B) x z (l + l') := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  obtain ⟨q, k1, k2, k3, k4⟩ := h'
  have key : ∀ i ≤ l, ∀ j, l < j → j ≤ l + l' → p i ≠ q (j - l) := by
    intro i hi j hj hj' e
    have e1 := hd _ (h4 i hi) (e ▸ k4 _ (by omega))
    have := k1.1 (j-l) (by omega) 0 (by omega) (by rw [← e, e1, k2])
    omega
  refine ⟨fun t => if t ≤ l then p t else q (t - l), ⟨?_, ?_⟩, by simpa using h2, ?_, ?_⟩
  · intro a ha b hb hab
    dsimp only at hab
    split_ifs at hab with h5 h6 h6
    · exact h1.1 a h5 b h6 hab
    · exact absurd hab (key a h5 b (by omega) hb)
    · exact absurd hab.symm (key b h6 a (by omega) ha)
    · have := k1.1 _ (by omega) _ (by omega) hab
      omega
  · intro a ha
    dsimp only
    rcases lt_trichotomy a l with h5 | h5 | h5
    · rw [ite_eq_left h5.le, ite_eq_left (by omega)]
      exact h1.2 a h5
    · subst h5
      rw [ite_eq_left le_rfl, ite_eq_right (by omega), h3, ← k2]
      have := k1.2 0 (by omega)
      have e : a + 1 - a = 0 + 1 := by omega
      rw [e]
      exact ⟨this.1, this.2.trans (by omega)⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have := k1.2 (a-l) (by omega)
      have e : a + 1 - l = a - l + 1 := by omega
      rw [e]
      exact ⟨this.1, this.2.trans (by omega)⟩
  · dsimp only
    split_ifs with h5
    · have : l' = 0 := by omega
      subst this
      rw [← k3, k2]; simpa using h3
    · simpa using k3
  · intro t ht
    dsimp only
    split_ifs with h5
    · exact Or.inl (h4 _ h5)
    · exact Or.inr (k4 _ (by omega))

lemma AltReach.left_mem (h : AltReach G M c A x y l) : x ∈ A := by
  obtain ⟨p, _, h2, _, h4⟩ := h; exact h2 ▸ h4 0 (Nat.zero_le _)

lemma AltReach.right_mem (h : AltReach G M c A x y l) : y ∈ A := by
  obtain ⟨p, _, _, h3, h4⟩ := h; exact h3 ▸ h4 l le_rfl

/-- A nonempty path has distinct endpoints. -/
lemma AltReach.ne (h : AltReach G M c A x y l) (hl : 0 < l) : x ≠ y := by
  obtain ⟨p, h1, h2, h3, _⟩ := h
  rintro rfl
  have := h1.1 0 (Nat.zero_le _) l le_rfl (h2.trans h3.symm)
  omega

/-- A path with one edge. -/
lemma AltReach.edge (h : G.Adj x y) (hc : M.Adj x y ↔ c % 2 = 1) (hx : x ∈ A) (hy : y ∈ A) :
    AltReach G M c A x y 1 := by
  refine ⟨fun t => if t = 0 then x else y, ⟨?_, ?_⟩, by simp, by simp, ?_⟩
  · intro a ha b hb hab
    dsimp only at hab
    split_ifs at hab with h1 h2 h2
    · omega
    · exact absurd hab h.ne
    · exact absurd hab.symm h.ne
    · omega
  · intro i hi
    obtain rfl : i = 0 := by omega
    simpa using ⟨h, hc⟩
  · intro i _
    dsimp only; split_ifs <;> assumption

lemma IsAltPath.matched (h : IsAltPath G M c p l) {i : ℕ} (hi : i < l) (hc : (i + c) % 2 = 1) :
    M.Adj (p i) (p (i+1)) := (h.2 i hi).2.2 hc

/-- **The splicing lemma**, a general form of Lemma 4.22. The even path `p` goes from `x` to `w`,
and the even path `q` goes from `s` to `v`. Both end with the matched edge `vw`, in opposite
directions. Either `s = x`, or neither starting point lies on the other path. In the first
alternative of the conclusion the set of the lemma is `U = {q t | 2a < t ≤ 2l}`. -/
theorem splicing (hM : IsMatching G M) {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (hp : IsAltPath G M 0 p (2*m)) (hq : IsAltPath G M 0 q (2*l))
    (e1 : p (2*m-1) = q (2*l)) (e2 : p (2*m) = q (2*l-1))
    (hs : p 0 = q 0 ∨ ((∀ t ≤ 2*l, p 0 ≠ q t) ∧ ∀ i ≤ 2*m, q 0 ≠ p i)) :
    (∃ a b, a < l ∧ b < m ∧ p (2*b) = q (2*a) ∧ (a = 0 → b = 0) ∧
      ∀ t, 2*a < t → t ≤ 2*l → ∃ d e, d % 2 = 1 ∧ e % 2 = 0 ∧
        AltReach G M 0 ({v | ∃ i ≤ 2*m, v = p i} ∪ {v | ∃ r, 2*a < r ∧ r ≤ 2*l ∧ v = q r})
          (p 0) (q t) d ∧
        AltReach G M 0 ({v | ∃ i ≤ 2*m, v = p i} ∪ {v | ∃ r, 2*a < r ∧ r ≤ 2*l ∧ v = q r})
          (p 0) (q t) e ∧
        d + e + 2*a + 1 ≤ 2*b + 2*m + 2*l) ∨
    (∃ L, L % 2 = 1 ∧ L + 1 ≤ 2*m + 2*l ∧
      AltReach G M 0 ({v | ∃ t ≤ 2*l, v = q t} ∪ {v | ∃ i ≤ 2*m, v = p i}) (q 0) (p 0) L) := by
  classical
  -- `p` does not meet `q 1, q 2, …` at its first vertex.
  have hp0 : ∀ t, 1 ≤ t → t ≤ 2*l → p 0 ≠ q t := by
    intro t h1 h2 h3
    rcases hs with h | h
    · have := hq.1 0 (by omega) t h2 (h ▸ h3); omega
    · exact h.1 t h2 h3
  have hq0 : ∀ i, 1 ≤ i → i ≤ 2*m → q 0 ≠ p i := by
    intro i h1 h2 h3
    rcases hs with h | h
    · have := hp.1 0 (by omega) i h2 (h.trans h3); omega
    · exact h.2 i h2 h3
  let Good : ℕ → Prop := fun a => a ≤ l ∧ ∃ b ≤ m, p (2*b) = q (2*a) ∧
    ∀ i < 2*b, ∀ t, 2*a ≤ t → t ≤ 2*l → p i ≠ q t
  -- The first point of `p` on `q (2k-1), …, q (2l)`.
  have contact : ∀ k, 1 ≤ k → k ≤ l → (∀ a, k ≤ a → ¬ Good a) →
      ∃ n t, n % 2 = 1 ∧ n < 2*m ∧ t % 2 = 0 ∧ 2*k ≤ t ∧ t ≤ 2*l ∧ p n = q t ∧
        ∀ i < n, ∀ r, 2*k-1 ≤ r → r ≤ 2*l → p i ≠ q r := by
    intro k hk hkl hbad
    have hex : ∃ n, n ≤ 2*m ∧ ∃ t, 2*k-1 ≤ t ∧ t ≤ 2*l ∧ p n = q t :=
      ⟨2*m, le_rfl, 2*l-1, by omega, by omega, e2⟩
    obtain ⟨hn, t, ht1, ht2, hnt⟩ := Nat.find_spec hex
    have hmin : ∀ i < Nat.find hex, ∀ r, 2*k-1 ≤ r → r ≤ 2*l → p i ≠ q r := by
      intro i hi r h1 h2 h3
      exact Nat.find_min hex hi ⟨by omega, r, h1, h2, h3⟩
    generalize Nat.find hex = n at *
    -- The partner of `q t` is also on this part of `q`.
    have hpart : ∃ r, 2*k-1 ≤ r ∧ r ≤ 2*l ∧ M.Adj (q t) (q r) ∧
        (t % 2 = 1 → r = t+1) ∧ (t % 2 = 0 → r + 1 = t) := by
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · refine ⟨t-1, by omega, by omega, ?_, by omega, by omega⟩
        have := hq.matched (i := t-1) (by omega) (by omega)
        rw [show t-1+1 = t by omega] at this
        exact this.symm
      · exact ⟨t+1, by omega, by omega, hq.matched (by omega) (by omega), by omega, by omega⟩
    obtain ⟨r, hr1, hr2, hr3, hr4, hr5⟩ := hpart
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hp0 t (by omega) ht2 hnt
    have hodd : n % 2 = 1 := by
      by_contra h
      have := hp.matched (i := n-1) (by omega) (by omega)
      rw [show n-1+1 = n by omega, hnt] at this
      exact hmin (n-1) (by omega) r hr1 hr2 (hM.2 _ _ _ this.symm hr3)
    have hteven : t % 2 = 0 := by
      by_contra h
      have hr6 := hr4 (by omega)
      have h1 := hp.matched (i := n) (by omega) (by omega)
      rw [hnt] at h1
      have h2 := hM.2 _ _ _ h1 hr3
      refine hbad ((t+1)/2) (by omega) ⟨by omega, (n+1)/2, by omega, ?_, ?_⟩
      · rw [show 2*((n+1)/2) = n+1 by omega, show 2*((t+1)/2) = t+1 by omega, h2, hr6]
      · intro i hi r' h3 h4 h5
        rcases Nat.lt_or_ge i n with h6 | h6
        · exact hmin i h6 r' (by omega) h4 h5
        · obtain rfl : i = n := by omega
          have := hq.1 t ht2 r' h4 (hnt.symm.trans h5)
          omega
    exact ⟨n, t, hodd, by omega, hteven, by omega, ht2, hnt, hmin⟩
  by_cases hA : ∃ a, Good a
  · left
    have hfin : ∃ a, Good a ∧ ∀ a', a < a' → ¬ Good a' := by
      obtain ⟨a0, h0⟩ := hA
      refine ⟨Nat.findGreatest Good l, Nat.findGreatest_spec h0.1 h0, fun a' h1 h2 => ?_⟩
      exact absurd (Nat.le_findGreatest h2.1 h2) (by omega)
    obtain ⟨a, ⟨hal, b, hbm, hab, hclean⟩, hmax⟩ := hfin
    have hal' : a < l := by
      rcases Nat.lt_or_ge a l with h | h
      · exact h
      · exfalso
        obtain rfl : a = l := by omega
        have := hp.1 (2*b) (by omega) (2*m-1) (by omega) (hab.trans e1.symm)
        omega
    have main : ∀ t, 2*a < t → t ≤ 2*l → ∃ n r, n % 2 = 1 ∧ n < 2*m ∧ r % 2 = 0 ∧
        t ≤ r ∧ r ≤ 2*l ∧ p n = q r ∧ 2*b ≤ n ∧ ∀ i < n, ∀ r, t ≤ r → r ≤ 2*l → p i ≠ q r := by
      intro t h1 h2
      obtain ⟨n, r, c1, c2, c3, c4, c5, c6, c7⟩ :=
        contact ((t+1)/2) (by omega) (by omega) (fun a' h => hmax a' (by omega))
      refine ⟨n, r, c1, c2, c3, by omega, c5, c6, ?_, fun i hi r h3 h4 => c7 i hi r (by omega) h4⟩
      by_contra h
      exact hclean n (by omega) r (by omega) c5 c6
    have hbm' : b < m := by
      obtain ⟨n, r, c1, c2, c3, c4, c5, c6, c7, _⟩ := main (2*l) (by omega) le_rfl
      omega
    refine ⟨a, b, hal', hbm', hab, ?_, ?_⟩
    · intro ha
      subst ha
      by_contra hb
      exact hq0 (2*b) (by omega) (by omega) (by simpa using hab.symm)
    intro t h1 h2
    obtain ⟨n, r, c1, c2, c3, c4, c5, c6, c7, c8⟩ := main t h1 h2
    have F : AltReach G M 0 ({v | ∃ i ≤ 2*b, v = p i} ∪ {v | ∃ r, 2*a ≤ r ∧ r ≤ t ∧ v = q r})
        (p 0) (q t) ((2*b - 0) + (t - 2*a)) := by
      refine (hp.seg (A := {v | ∃ i ≤ 2*b, v = p i}) (i := 0) (j := 2*b) (by omega) (by omega)
          (fun i _ hi => ⟨i, hi, rfl⟩)).glue
        (y := p (2*b)) ?_ ?_
      · rw [hab]
        exact (hq.seg (A := {v | ∃ r, 2*a ≤ r ∧ r ≤ t ∧ v = q r}) (i := 2*a) (j := t) (by omega) h2
            (fun i h h' => ⟨i, h, h', rfl⟩)).congr
          (by omega)
      · rintro v ⟨i, hi, rfl⟩ ⟨r', h3, h4, h5⟩
        rcases Nat.lt_or_ge i (2*b) with h6 | h6
        · exact absurd h5 (hclean i h6 r' h3 (by omega))
        · rw [show i = 2*b by omega]
    have R : AltReach G M 0 ({v | ∃ i ≤ n, v = p i} ∪ {v | ∃ r', t ≤ r' ∧ r' ≤ r ∧ v = q r'})
        (p 0) (q t) ((n - 0) + (r - t)) := by
      refine (hp.seg (A := {v | ∃ i ≤ n, v = p i}) (i := 0) (j := n) (by omega) (by omega)
          (fun i _ hi => ⟨i, hi, rfl⟩)).glue
        (y := p n) ?_ ?_
      · rw [c6]
        exact (hq.segRev (A := {v | ∃ r', t ≤ r' ∧ r' ≤ r ∧ v = q r'}) (i := t) (j := r) c4 c5
            (fun i h h' => ⟨i, h, h', rfl⟩)).congr
          (by omega)
      · rintro v ⟨i, hi, rfl⟩ ⟨r', h3, h4, h5⟩
        rcases Nat.lt_or_ge i n with h6 | h6
        · exact absurd h5 (c8 i h6 r' h3 (by omega))
        · rw [show i = n by omega]
    have F' := F.mono (B := {v | ∃ i ≤ 2*m, v = p i} ∪ {v | ∃ r, 2*a < r ∧ r ≤ 2*l ∧ v = q r}) (by
      rintro v (⟨i, hi, rfl⟩ | ⟨r', h3, h4, rfl⟩)
      · exact Or.inl ⟨i, by omega, rfl⟩
      · rcases Nat.lt_or_ge (2*a) r' with h6 | h6
        · exact Or.inr ⟨r', h6, by omega, rfl⟩
        · exact Or.inl ⟨2*b, by omega, by rw [hab, show r' = 2*a by omega]⟩)
    have R' := R.mono (B := {v | ∃ i ≤ 2*m, v = p i} ∪ {v | ∃ r, 2*a < r ∧ r ≤ 2*l ∧ v = q r}) (by
      rintro v (⟨i, hi, rfl⟩ | ⟨r', h3, h4, rfl⟩)
      · exact Or.inl ⟨i, by omega, rfl⟩
      · exact Or.inr ⟨r', by omega, by omega, rfl⟩)
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · exact ⟨_, _, by omega, by omega, R', F', by omega⟩
    · exact ⟨_, _, by omega, by omega, F', R', by omega⟩
  · right
    push Not at hA
    obtain ⟨n, t, c1, c2, c3, c4, c5, c6, c7⟩ := contact 1 le_rfl hl (fun a _ => hA a)
    refine ⟨(t - 0) + (n - 0), by omega, by omega, ?_⟩
    refine ((hq.seg (A := {v | ∃ r ≤ t, v = q r}) (i := 0) (j := t) (by omega) c5
      (fun i _ hi => ⟨i, hi, rfl⟩)).glue (B := {v | ∃ i ≤ n, v = p i}) (y := q t) ?_ ?_).mono ?_
    · rw [← c6]
      exact (hp.segRev (A := {v | ∃ i ≤ n, v = p i}) (i := 0) (j := n) (by omega) (by omega)
        (fun i _ h' => ⟨i, h', rfl⟩)).congr (by omega)
    · rintro v ⟨r, hr, rfl⟩ ⟨i, hi, h5⟩
      rcases Nat.lt_or_ge i n with h6 | h6
      · rcases Nat.eq_zero_or_pos r with h7 | h7
        · subst h7
          rcases Nat.eq_zero_or_pos i with h8 | h8
          · subst h8
            exact absurd ⟨by omega, 0, by omega, by simpa using h5.symm, by simp⟩ (hA 0)
          · exact absurd h5 (hq0 i h8 (by omega))
        · exact absurd h5.symm (c7 i h6 r (by omega) (by omega))
      · rw [h5, show i = n by omega, c6]
    · rintro v (⟨r, hr, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨r, by omega, rfl⟩
      · exact Or.inr ⟨i, by omega, rfl⟩

/-- **Lemma 4.22**, with the bound of the article and with `U = {q t | 2a < t ≤ 2l}`. In the
notation of its proof, this is `q'` without its first vertex `x'`. -/
theorem lemma_4_22 (hM : IsMatching G M) {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (hp : IsAltPath G M 0 p (2*m)) (hq : IsAltPath G M 0 q (2*l)) (h0 : p 0 = q 0)
    (e1 : p (2*m-1) = q (2*l)) (e2 : p (2*m) = q (2*l-1)) :
    ∃ U : Set V, U ⊆ {v | ∃ t ≤ 2*l, v = q t} ∧ q (2*l-1) ∈ U ∧ q (2*l) ∈ U ∧ p 0 ∉ U ∧
      ∀ z ∈ U, ∃ d e, d % 2 = 1 ∧ e % 2 = 0 ∧
        AltReach G M 0 (U ∪ {v | ∃ i ≤ 2*m, v = p i}) (p 0) z d ∧
        AltReach G M 0 (U ∪ {v | ∃ i ≤ 2*m, v = p i}) (p 0) z e ∧
        d + e + 3 ≤ 2*l + 2*(2*m) := by
  rcases splicing hM hm hl hp hq e1 e2 (Or.inl h0) with ⟨a, b, ha, hb, hab, -, h⟩ | ⟨L, h1, -, h2⟩
  · refine ⟨{v | ∃ r, 2*a < r ∧ r ≤ 2*l ∧ v = q r}, ?_, ⟨_, by omega, by omega, rfl⟩,
      ⟨_, by omega, le_rfl, rfl⟩, ?_, ?_⟩
    · rintro v ⟨r, _, h2, rfl⟩; exact ⟨r, h2, rfl⟩
    · rintro ⟨r, h1, h2, h3⟩
      have := hq.1 0 (by omega) r h2 (h0 ▸ h3)
      omega
    · rintro z ⟨r, h1, h2, rfl⟩
      obtain ⟨d, e, hd, he, hP, hQ, hs⟩ := h r h1 h2
      rw [Set.union_comm] at hP hQ
      exact ⟨d, e, hd, he, hP, hQ, by omega⟩
  · exact absurd h0.symm (h2.ne (by omega))

/-- **Lemma 4.13**. -/
theorem lemma_4_13 {u : V} {A B : Set V} (hu : ∀ v, ¬ M.Adj u v) {k r : ℕ}
    (hk : k % 2 = 0) (hr : r % 2 = 1)
    (h : AltReach G M 0 A u y k) (h' : AltReach G M 0 B y z r) :
    ∃ L ≤ k + r, L % 2 = 1 ∧ (AltReach G M 0 (A ∪ B) u y L ∨ AltReach G M 0 (A ∪ B) u z L) := by
  classical
  obtain ⟨p, hp, rfl, hp2, hp3⟩ := h
  obtain ⟨q, hq, hq1, rfl, hq3⟩ := h'
  have hex : ∃ i, i ≤ k ∧ ∃ j ≤ r, p i = q j := ⟨k, le_rfl, 0, by omega, hp2.trans hq1.symm⟩
  obtain ⟨hi, j, hj, hij⟩ := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, ∀ j ≤ r, p i ≠ q j := fun i h1 j h2 h3 =>
    Nat.find_min hex h1 ⟨by omega, j, h2, h3⟩
  generalize Nat.find hex = i at *
  have hpre : AltReach G M 0 ({v | ∃ t ≤ i, v = p t} ∩ A) (p 0) (p i) (i - 0) :=
    hp.seg (by omega) hi (fun t _ h => ⟨⟨t, h, rfl⟩, hp3 t (by omega)⟩)
  have hdis : ∀ v, v ∈ ({v | ∃ t ≤ i, v = p t} ∩ A) → v ∈ ({v | ∃ t ≤ r, v = q t} ∩ B) →
      v = p i := by
    rintro v ⟨⟨t, ht, rfl⟩, -⟩ ⟨⟨s, hs, h5⟩, -⟩
    rcases Nat.lt_or_ge t i with h6 | h6
    · exact absurd h5 (hmin t h6 s hs)
    · rw [show t = i by omega]
  have hsub : ({v | ∃ t ≤ i, v = p t} ∩ A) ∪ ({v | ∃ t ≤ r, v = q t} ∩ B) ⊆ A ∪ B :=
    Set.union_subset_union Set.inter_subset_right Set.inter_subset_right
  have fwd : (i + j) % 2 = 0 → AltReach G M 0 (A ∪ B) (p 0) (q r) ((i-0) + (r - j)) := by
    intro hpar
    refine (hpre.glue (B := {v | ∃ t ≤ r, v = q t} ∩ B) ?_ hdis).mono hsub
    rw [hij]
    exact (hq.seg (A := {v | ∃ t ≤ r, v = q t} ∩ B) hj le_rfl
        (fun t _ h => ⟨⟨t, h, rfl⟩, hq3 t h⟩)).congr (by omega)
  have bwd : (i + j) % 2 = 1 → AltReach G M 0 (A ∪ B) (p 0) y ((i-0) + (j - 0)) := by
    intro hpar
    refine (hpre.glue (B := {v | ∃ t ≤ r, v = q t} ∩ B) ?_ hdis).mono hsub
    rw [hij, ← hq1]
    exact (hq.segRev (A := {v | ∃ t ≤ r, v = q t} ∩ B) (i := 0) (by omega) hj
      (fun t _ h => ⟨⟨t, by omega, rfl⟩, hq3 t (by omega)⟩)).congr (by omega)
  rcases Nat.mod_two_eq_zero_or_one (i + j) with hpar | hpar
  · exact ⟨_, by omega, by omega, Or.inr (fwd hpar)⟩
  · exact ⟨_, by omega, by omega, Or.inl (bwd hpar)⟩

end CsokaLippner
