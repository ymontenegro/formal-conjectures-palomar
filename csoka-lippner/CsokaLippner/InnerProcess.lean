/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.SpecialMoments
public import CsokaLippner.PathSplicing

@[expose] public section

/-!
# The process inside a family

The growth of a family follows the process of Definition 4.2 for another matching. This gives Claim
4.21.
-/

namespace CsokaLippner
variable {V : Type*} {G M : SimpleGraph V} {S : Set V} {X : ℕ → Set V}
  {E : ℕ → Set (V × V)} {d n i k l : ℕ} {x : V} {m m' : ℕ → ℕ}

/-- The matching `M` without the edge of `x`. -/
def eraseAt (M : SimpleGraph V) (x : V) : SimpleGraph V where
  Adj u v := M.Adj u v ∧ u ≠ x ∧ v ≠ x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma eraseAt_matching (hM : IsMatching G M) : IsMatching G (eraseAt M x) :=
  ⟨fun _ _ h => hM.1 h.1, fun _ _ _ h h' => hM.2 _ _ _ h.1 h'.1⟩

/-- The even alternating paths from `x` are the same for `M` and for `M` without the edge of `x`. -/
lemma isAltPath_eraseAt (hM : IsMatching G M) {p : ℕ → V} (h0 : p 0 = x) (hl : 2 ≤ l) :
    IsAltPath G (eraseAt M x) 0 p l ↔ IsAltPath G M 0 p l := by
  have key : (∀ i ≤ l, ∀ j ≤ l, p i = p j → i = j) → ∀ i, 1 ≤ i → i < l →
      ((eraseAt M x).Adj (p i) (p (i+1)) ↔ M.Adj (p i) (p (i+1))) := by
    intro hinj i h1 h2
    have a : p i ≠ x := fun h => by have := hinj i h2.le 0 (by omega) (h.trans h0.symm); omega
    have b : p (i+1) ≠ x := fun h => by
      have := hinj (i+1) h2 0 (by omega) (h.trans h0.symm); omega
    exact ⟨fun h => h.1, fun h => ⟨h, a, b⟩⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ⟨(h2 i hi).1, ?_⟩⟩
    rcases Nat.eq_zero_or_pos i with rfl | h
    · refine ⟨fun h => ?_, fun h => by omega⟩
      exfalso
      have h3 := ((h2 1 (by omega)).2.2 (by omega)).1
      have := h1 0 (by omega) 2 hl (hM.2 _ _ _ h.symm h3)
      omega
    · rw [← key h1 i h hi]; exact (h2 i hi).2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ⟨(h2 i hi).1, ?_⟩⟩
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact ⟨fun h => absurd h0 h.2.1, fun h => by omega⟩
    · rw [key h1 i h hi]; exact (h2 i hi).2

lemma mem_FX : ∀ k, x ∈ FX G M S X x m k
  | 0 => rfl
  | k+1 => Or.inl (mem_FX k)

/-- The sets `{x} ∪ FX_k` are the process of Definition 4.2 for the matching without the edge of
`x`, starting from `{x}`. -/
lemma FX_process (hM : IsMatching G M) :
    Process G (eraseAt M x) {x} (FX G M S X x m) (fun k => {e | e.2 ∉ BothSet G M S X (m k)}) where
  matching := eraseAt_matching hM
  free := by rintro s rfl v h; exact h.2.1 rfl
  zero := rfl
  succ k := by
    have hx := mem_FX (G := G) (M := M) (S := S) (X := X) (x := x) (m := m) k
    change grow _ _ _ _ _ _ = _
    unfold grow
    congr 1; ext v
    constructor
    · rintro ⟨hv, w, hw, hvw, j, hj, p, h1, h2, h3⟩
      exact ⟨hv, w, hw, ⟨hvw, fun h => hv (h ▸ hx), fun h => hw (h ▸ hx)⟩, j, hj, p,
        (isAltPath_eraseAt hM h2 (by omega)).2 h1, h2, h3⟩
    · rintro ⟨hv, w, hw, hvw, j, hj, p, h1, h2, h3⟩
      exact ⟨hv, w, hw, hvw.1, j, hj, p, (isAltPath_eraseAt hM h2 (by omega)).1 h1, h2, h3⟩

lemma FX_congr : ∀ k, (∀ j < k, m j = m' j) → FX G M S X x m k = FX G M S X x m' k
  | 0, _ => rfl
  | k+1, h => by
    have ih := FX_congr k (fun j hj => h j (by omega))
    simp only [FX, ih, h k (by omega)]

lemma stageStart_congr (h : ∀ j < k, m j = m' j) (hk : 1 ≤ k) : stageStart m k =
    stageStart m' k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  simp only [stageStart, h j (by omega)]

variable [Fintype V]

lemma SpecialMoments.stageStart_le (hL : SpecialMoments G M S X d x m i) (hk : k < i) :
    stageStart m k ≤ m k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact le_rfl
  · exact hL.ge k h hk

lemma SpecialMoments.stageStart_mono (hL : SpecialMoments G M S X d x m i) (hk : k ≤ l)
    (hl : l ≤ i) : stageStart m k ≤ stageStart m l := by
  induction l, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
    have := hL.stageStart_le (show l < i by omega)
    have := ih (by omega)
    have e : stageStart m (l+1) = m l + 2*l := rfl
    omega

lemma SpecialMoments.isTough_at (H : Process G M S X E) (hL : SpecialMoments G M S X d x m i)
    (ht : IsTough G M S X n x)
    (hk : k < i) (hn : stageStart m i ≤ n) : IsTough G M S X (m k) x ∧
        IsTough G M S X (m k + 2*k) x := by
  have h1 : m 0 ≤ stageStart m k := hL.stageStart_mono (Nat.zero_le k) hk.le
  have h2 := hL.stageStart_le hk
  have h3 : stageStart m (k+1) ≤ stageStart m i := hL.stageStart_mono hk le_rfl
  have e : stageStart m (k+1) = m k + 2*k := rfl
  exact ⟨H.tough_between hL.tough ht (by omega) (by omega),
    H.tough_between hL.tough ht (by omega) (by omega)⟩

/-- Claim 4.21 at the time `n_i`. -/
theorem Process.FX_sub (H : Process G M S X E) (hL : SpecialMoments G M S X d x m i)
    (ht : IsTough G M S X n x)
    (hn : stageStart m i ≤ n) : ∀ k ≤ i, FX G M S X x m k ⊆ family G M S X (stageStart m k) x ∪
    {x} := by
  intro k
  induction k with
  | zero => intro _ v hv; exact Or.inr hv
  | succ k ih =>
    intro hk
    obtain ⟨t1, t2⟩ := hL.isTough_at H ht (show k < i by omega) hn
    have hnk := hL.stageStart_le (show k < i by omega)
    have t0 : IsTough G M S X (stageStart m k) x :=
      H.tough_between hL.tough ht (hL.stageStart_mono (Nat.zero_le k) (by omega))
        ((hL.stageStart_mono (by omega) le_rfl).trans hn)
    have ih' : FX G M S X x m k ⊆ family G M S X (m k) x ∪ {x} :=
      (ih (by omega)).trans (Set.union_subset_union_left _ (H.family_mono t0.1 hnk))
    rintro v (hv | ⟨hv, w, hw, hvw, j, hj, p, h1, h2, h3, h4, h5⟩)
    · exact (Set.union_subset_union_left _ (H.family_mono t1.1 (Nat.le_add_right _ _))) (ih' hv)
    · have hp0 : p 0 = x := h2
      have hB : p (2*j+1) ∈ BothSet G M S X (m k) := by simpa using h4
      have := H.mem_family_of_path t1 t2 hj h1 hp0 (fun r hr hr' => by
        rcases ih' (h3 r hr') with h | h
        · exact h
        · have := h1.1 r (by omega) 0 (by omega) (Eq.trans h hp0.symm); omega) hB
      rcases h5 with ⟨e, -⟩ | ⟨-, e⟩
      · exact Or.inl (e ▸ this.1)
      · exact Or.inl (e ▸ this.2)

/-- **Claim 4.21**: `FX_i` is contained in the family of `x` when the counter is `i`. -/
theorem Process.claim_4_21 (H : Process G M S X E) (hc : Counter G M S X d x n m i)
    (ht : IsTough G M S X n x) : FX G M S X x m i \ {x} ⊆ family G M S X n x := by
  rintro v ⟨hv, hvx⟩
  have t0 : IsTough G M S X (stageStart m i) x :=
    H.tough_between hc.life.tough ht (hc.life.stageStart_mono (Nat.zero_le i) le_rfl) hc.le
  rcases H.FX_sub hc.life ht hc.le i le_rfl hv with h | h
  · exact H.family_mono t0.1 hc.le h
  · exact absurd h hvx

/-- The counter exists while `x` is tough. -/
theorem Process.exists_counter (_ : Process G M S X E) (ht : IsTough G M S X n x) :
    ∃ m i, Counter G M S X d x n m i := by
  classical
  let Q : ℕ → Prop := fun i => ∃ m, SpecialMoments G M S X d x m i ∧ 1 ≤ i ∧ stageStart m i ≤ n
  have hex : ∃ j, IsTough G M S X j x := ⟨n, ht⟩
  have h1 : Q 1 := ⟨fun _ => Nat.find hex, ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj,
    by omega, by omega, by omega⟩, le_rfl, by simpa [stageStart] using Nat.find_min' hex ht⟩
  have hb : ∀ i, Q i → i ≤ n + 1 := by
    rintro i ⟨m, hL, hi, hn⟩
    have key : ∀ k, k + 1 ≤ i → k ≤ stageStart m (k+1) := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have := ih (by omega)
        have := hL.stageStart_le (show k+1 < i by omega)
        change k+1 ≤ m (k+1) + 2*(k+1)
        omega
    have := key (i-1) (by omega)
    rw [show i-1+1 = i by omega] at this
    omega
  have hs := Nat.findGreatest_spec (P := Q) (hb 1 h1) h1
  have hmax : ∀ j, Q j → j ≤ Nat.findGreatest Q (n+1) := fun j hj =>
    Nat.le_findGreatest (hb j hj) hj
  generalize Nat.findGreatest Q (n+1) = i at *
  obtain ⟨m, hL, hi, hn⟩ := hs
  refine ⟨m, i, hL, hi, hn, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0, hj0', hj0n⟩ := hcon
  have hexj : ∃ j, stageStart m i ≤ j ∧ leavingEdges G M S X (FX G M S X x m i) j ≤ d :=
      ⟨j0, hj0, hj0'⟩
  obtain ⟨g1, g2⟩ := Nat.find_spec hexj
  have g3 := Nat.find_min' hexj ⟨hj0, hj0'⟩
  have g4 : ∀ j < Nat.find hexj, stageStart m i ≤ j → d <
      leavingEdges G M S X (FX G M S X x m i) j :=
    fun j hj hj' => by
      by_contra h
      exact Nat.find_min hexj hj ⟨hj', not_lt.1 h⟩
  generalize Nat.find hexj = μ at *
  let m2 : ℕ → ℕ := fun j => if j = i then μ else m j
  have e1 : ∀ j, j ≠ i → m2 j = m j := fun j hj => by simp [m2, hj]
  have e2 : m2 i = μ := by simp [m2]
  have eF : ∀ k ≤ i, FX G M S X x m2 k = FX G M S X x m k := fun k hk =>
    FX_congr k fun j hj => e1 j (by omega)
  have eN : ∀ k ≤ i, 1 ≤ k → stageStart m2 k = stageStart m k := fun k hk hk1 =>
    stageStart_congr (fun j hj => e1 j (by omega)) hk1
  have : Q (i+1) := by
    refine ⟨m2, ⟨?_, ?_, ?_, ?_, ?_⟩, by omega, ?_⟩
    · rw [e1 0 (by omega)]; exact hL.tough
    · rw [e1 0 (by omega)]; exact hL.tough_min
    · intro k hk1 hk
      rw [eN k (by omega) hk1]
      rcases Nat.lt_or_ge k i with h | h
      · rw [e1 k (by omega)]; exact hL.ge k hk1 h
      · obtain rfl : k = i := by omega
        rw [e2]; exact g1
    · intro k hk1 hk
      rw [eF k (by omega)]
      rcases Nat.lt_or_ge k i with h | h
      · rw [e1 k (by omega)]; exact hL.le k hk1 h
      · obtain rfl : k = i := by omega
        rw [e2]; exact g2
    · intro k hk1 hk j
      rw [eF k (by omega), eN k (by omega) hk1]
      rcases Nat.lt_or_ge k i with h | h
      · rw [e1 k (by omega)]; exact hL.min k hk1 h j
      · obtain rfl : k = i := by omega
        rw [e2]; exact fun h1 h2 => g4 j h2 h1
    · change m2 i + 2*i ≤ n
      rw [e2]; omega
  have := hmax _ this
  omega

/-- The special moments of `x` are determined. -/
theorem SpecialMoments.unique (h : SpecialMoments G M S X d x m i)
    (h' : SpecialMoments G M S X d x m' n) :
    ∀ k, k < i → k < n → m k = m' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hk'
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rcases lt_trichotomy (m 0) (m' 0) with g | g | g
      · exact absurd h.tough (h'.tough_min _ g)
      · exact g
      · exact absurd h'.tough (h.tough_min _ g)
    · have eq : ∀ j < k, m j = m' j := fun j hj => ih j hj (by omega) (by omega)
      have eF := FX_congr (G := G) (M := M) (S := S) (X := X) (x := x) k eq
      have eN := stageStart_congr eq hk1
      rcases lt_trichotomy (m k) (m' k) with g | g | g
      · have a := h'.min k hk1 hk' (m k) (eN ▸ h.ge k hk1 hk) g
        have b := h.le k hk1 hk
        rw [eF] at b; omega
      · exact g
      · have a := h.min k hk1 hk (m' k) (eN ▸ h'.ge k hk1 hk') g
        have b := h'.le k hk1 hk'
        rw [eF] at a; omega

end CsokaLippner
