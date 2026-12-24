/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import PeakNesting.Heights
public import PeakNesting.Cliques

/-!
# Area sequences and bicolored Motzkin paths

Theorem 3.8 (i) of the paper: `DP(m+1)` is in bijection with bicolored Motzkin paths of length `m`,
and the peak-nesting is the height plus one. The word of `a` records, at each `v`, whether a
peak-clique ends at `v` and whether one starts at `v + 1`: `U` (only starts), `D` (only ends),
`H` (neither), `H*` (both).
-/

@[expose] public section

open Finset PnestULC PnestULC.Step

namespace UIG

open Classical in
/-- `φ a`, as a word on `ℕ`. -/
noncomputable def word {n : ℕ} (a : Fin n → ℕ) (v : ℕ) : Step :=
  if IsEnd a v then (if IsStart a (v + 1) then Hs else D)
  else (if IsStart a (v + 1) then U else H)

/-- The bijection `φ` of Theorem 3.8. -/
noncomputable def phi {m : ℕ} (a : Fin (m + 1) → ℕ) : Fin m → Step := fun i => word a i

lemma isEnd_iff_word {n : ℕ} (a : Fin n → ℕ) (v : ℕ) :
    IsEnd a v ↔ word a v = D ∨ word a v = Hs := by
  unfold word; split_ifs <;> simp_all

lemma isStart_iff_word {n : ℕ} (a : Fin n → ℕ) (v : ℕ) :
    IsStart a (v + 1) ↔ word a v = U ∨ word a v = Hs := by
  unfold word; split_ifs <;> simp_all

variable {m : ℕ}

/-- Theorem 3.8 (i): the height of the path at `v`, plus one, is the peak-nesting of `v`. -/
lemma run_word {a : Fin (m + 1) → ℕ} (ha : a ∈ DP (m + 1)) :
    ∀ v ≤ m, run (word a) 0 v + 1 = pn a v := by
  classical
  intro v
  induction v with
  | zero => intro _; rw [pn_first ha (by omega)]; rfl
  | succ v ih =>
    intro hv
    have h1 := ih (by omega)
    have h2 := pn_succ ha (show v + 1 < m + 1 by omega)
    have h3 := pn_pos ha (show v + 1 < m + 1 by omega)
    rw [run]
    by_cases hE : IsEnd a v <;> by_cases hS : IsStart a (v + 1) <;>
      simp only [word, hE, hS, ite_true, ite_false, next] at * <;> omega

/-- `1*` occurs at `v` exactly when `v + 1` has no neighbour to its left. -/
lemma marked_iff {a : Fin (m + 1) → ℕ} (ha : a ∈ DP (m + 1)) {v : ℕ} (hv : v < m) :
    (word a v = Hs ∧ run (word a) 0 v = 0) ↔ L a (v + 1) = v + 1 := by
  classical
  have h1 := run_word ha v hv.le
  have h2 := pn_succ ha (show v + 1 < m + 1 by omega)
  have hle := L_le a (show v + 1 < m + 1 by omega)
  have hlv := L_le a (show v < m + 1 by omega)
  constructor
  · rintro ⟨hw, hr⟩
    have hE : IsEnd a v := (isEnd_iff_word a v).2 (Or.inr hw)
    have hS : IsStart a (v + 1) := (isStart_iff_word a v).2 (Or.inr hw)
    rw [ite_eq_left hE, ite_eq_left hS] at h2
    have hpn : pn a (v + 1) = 1 := by omega
    obtain ⟨j, hj, hjv⟩ := hS
    obtain ⟨k, k1, k2, k3, k4⟩ := exists_end ha hj
    obtain ⟨l, l1, l2, l3, l4⟩ := exists_end ha (show v + 1 < m + 1 by omega)
    have hk := L_le a k2
    rw [pn, card_eq_one] at hpn
    obtain ⟨x, hx⟩ := hpn
    have e1 : k ∈ ({x} : Finset ℕ) := by
      rw [← hx, mem_filter, mem_range]; exact ⟨k2, k4, by omega, by omega⟩
    have e2 : l ∈ ({x} : Finset ℕ) := by
      rw [← hx, mem_filter, mem_range]; exact ⟨l2, l4, by omega, l1⟩
    rw [mem_singleton] at e1 e2
    subst e1; subst e2
    omega
  · intro h
    have hE : IsEnd a v := by unfold IsEnd; omega
    have hS : IsStart a (v + 1) := ⟨v + 1, by omega, h⟩
    refine ⟨by simp [word, hE, hS], ?_⟩
    rw [ite_eq_left hE, ite_eq_left hS] at h2
    have hpn : pn a (v + 1) ≤ 1 := by
      have h1 := card_start ha (v + 1)
      rw [ite_eq_left hS] at h1
      refine le_trans (card_le_card fun j => ?_) h1.le
      simp only [mem_filter, mem_range]
      rintro ⟨j1, j2, j3, j4⟩
      have := L_mono ha j4
      exact ⟨j1, j2, by omega⟩
    omega

lemma phi_isPath {a : Fin (m + 1) → ℕ} (ha : a ∈ DP (m + 1)) (c : Bool)
    (hc : c = true → (Γ a).Connected) : IsPath c 0 (List.ofFn (phi a)) := by
  classical
  refine (isPath_ofFn c m (word a) 0).2 ⟨?_, fun v hv => ⟨fun hw => ?_, ?_⟩⟩
  · have h1 := run_word ha m le_rfl
    have h2 := pn_last a (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel] at h2
    omega
  · have h1 := run_word ha v hv.le
    have h2 := pn_succ ha (show v + 1 < m + 1 by omega)
    have h3 := pn_pos ha (show v + 1 < m + 1 by omega)
    have hE : IsEnd a v := (isEnd_iff_word a v).2 (Or.inl hw)
    have hS : ¬ IsStart a (v + 1) := by rw [isStart_iff_word, hw]; simp
    rw [ite_eq_left hE, ite_eq_right hS] at h2
    omega
  · rintro hw ⟨hc', hr⟩
    have h1 := (marked_iff ha hv).1 ⟨hw, hr⟩
    have h2 := (connected_iff ha (Nat.succ_pos m)).1 (hc hc') v (by omega)
    omega

lemma connected_of_phi {a : Fin (m + 1) → ℕ} (ha : a ∈ DP (m + 1))
    (h : IsPath true 0 (List.ofFn (phi a))) : (Γ a).Connected := by
  have h' := (isPath_ofFn true m (word a) 0).1 h
  refine (connected_iff ha (Nat.succ_pos m)).2 fun v hv => ?_
  have hle := L_le a hv
  by_contra hlt
  obtain ⟨h1, h2⟩ := (marked_iff ha (show v < m by omega)).2 (by omega)
  exact (h'.2 v (by omega)).2 h1 ⟨rfl, h2⟩

/-- Lemma 3.11: `pnest(a) = height + 1`. -/
lemma pnest_eq_height {a : Fin (m + 1) → ℕ} (ha : a ∈ DP (m + 1)) :
    pnest (Γ a) = height 0 (List.ofFn (phi a)) + 1 := by
  have key : ∀ k, pnest (Γ a) ≤ k + 1 ↔ height 0 (List.ofFn (phi a)) ≤ k := by
    intro k
    rw [pnest_le_iff ha]
    refine Iff.trans ?_ (height_ofFn_le m k (word a) 0).symm
    constructor
    · intro h v hv
      have := h v (by omega); have := run_word ha v hv; omega
    · intro h v hv
      have := h v (by omega); have := run_word ha v (by omega); omega
  have hpos : 0 < pnest (Γ a) := by
    by_contra h0
    have := (pnest_le_iff ha 0).1 (by omega) 0 (by omega)
    rw [pn_first ha (by omega)] at this
    omega
  have h1 := (key (pnest (Γ a) - 1)).1 (by omega)
  have h2 := (key _).2 le_rfl
  omega

/-! ### Injectivity -/

lemma L_step_le {a b : Fin (m + 1) → ℕ} (ha : a ∈ DP (m + 1)) (hb : b ∈ DP (m + 1))
    (hab : phi a = phi b)
    {v : ℕ} (hv : v < m) (h : L a v = L b v) : L a (v + 1) ≤ L b (v + 1) := by
  have hw : ∀ v < m, word a v = word b v := fun v hv => congrFun hab ⟨v, hv⟩
  by_cases hE : IsEnd b v
  · have hE' := hE
    unfold IsEnd at hE'
    have hle := L_le b (show v + 1 < m + 1 by omega)
    obtain ⟨s, hs⟩ : ∃ s, L b (v + 1) = s + 1 := ⟨L b (v + 1) - 1, by omega⟩
    have hS : IsStart b (s + 1) := ⟨v + 1, by omega, hs⟩
    rw [isStart_iff_word, ← hw s (by omega), ← isStart_iff_word] at hS
    obtain ⟨j, hj, hjs⟩ := hS
    have : v < j := by
      by_contra hc
      have := L_mono ha (show j ≤ v by omega)
      omega
    have := L_mono ha (show v + 1 ≤ j by omega)
    omega
  · have hE' : ¬ IsEnd a v := by rwa [isEnd_iff_word, hw v hv, ← isEnd_iff_word]
    have h1 : L a (v + 1) ≤ L a v := not_lt.1 hE'
    have h2 := L_mono hb (Nat.le_succ v)
    simp only [Nat.succ_eq_add_one] at h2
    omega

lemma phi_injOn {a b : Fin (m + 1) → ℕ} (ha : a ∈ DP (m + 1)) (hb : b ∈ DP (m + 1))
    (hab : phi a = phi b) : a = b := by
  have hL : ∀ v ≤ m, L a v = L b v := by
    intro v
    induction v with
    | zero =>
      intro _
      have := L_le a (show 0 < m + 1 by omega); have := L_le b (show 0 < m + 1 by omega); omega
    | succ v ih =>
      intro hv
      exact le_antisymm (L_step_le ha hb hab (by omega) (ih (by omega)))
        (L_step_le hb ha hab.symm (by omega) (ih (by omega)).symm)
  funext i
  have h1 := hL i (by omega)
  have h2 := (mem_DP.1 ha).1 i
  have h3 := (mem_DP.1 hb).1 i
  rw [L_of_lt, L_of_lt] at h1
  omega

/-! ### Surjectivity -/

/-- Right ends read off a word. -/
def wEnd (w : ℕ → Step) (v : ℕ) : Prop := w v = D ∨ w v = Hs

/-- Left ends read off a word (vertex `0` is always one). -/
def wStart (w : ℕ → Step) : ℕ → Prop
  | 0 => True
  | v + 1 => w v = U ∨ w v = Hs

instance (w : ℕ → Step) : DecidablePred (wEnd w) := fun _ => by unfold wEnd; infer_instance
instance (w : ℕ → Step) : DecidablePred (wStart w) := fun v => by
  cases v <;> unfold wStart <;> infer_instance

/-- Height of the path plus one = (cliques started) - (cliques ended). -/
lemma run_count (w : ℕ → Step) (m : ℕ) (h : ∀ i < m, w i = D → run w 0 i ≠ 0) :
    ∀ i ≤ m, run w 0 i + 1 + Nat.count (wEnd w) i = Nat.count (wStart w) (i + 1) := by
  intro i
  induction i with
  | zero => intro _; simp [run, Nat.count_succ, wStart]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := h i (by omega)
    rw [Nat.count_succ (wStart w) (i + 1), Nat.count_succ (wEnd w) i, ← h1, run]
    rcases (show w i = U ∨ w i = D ∨ w i = H ∨ w i = Hs by cases w i <;> simp) with
      hw | hw | hw | hw
    · simp [hw, next, wEnd, wStart]; omega
    · have := h2 hw
      simp [hw, next, wEnd, wStart]; omega
    · simp [hw, next, wEnd, wStart]
    · simp [hw, next, wEnd, wStart]; omega

lemma exists_count_eq (p : ℕ → Prop) [DecidablePred p] (t : ℕ) :
    ∀ N, t ≤ Nat.count p N → ∃ j ≤ N, Nat.count p j = t := by
  intro N
  induction N with
  | zero => intro h; exact ⟨0, le_rfl, by simp at h ⊢; omega⟩
  | succ N ih =>
    intro h
    by_cases h' : t ≤ Nat.count p N
    · obtain ⟨j, h1, h2⟩ := ih h'; exact ⟨j, by omega, h2⟩
    · refine ⟨N + 1, le_rfl, ?_⟩
      rw [Nat.count_succ] at h ⊢
      split_ifs at h ⊢ <;> omega

lemma phi_surj (c : Bool) (w₀ : Fin m → Step) (hw₀ : IsPath c 0 (List.ofFn w₀)) :
    ∃ a ∈ DP (m + 1), phi a = w₀ := by
  -- extend the word by `U`, so that there are infinitely many starts and no further ends
  let w : ℕ → Step := fun v => if h : v < m then w₀ ⟨v, h⟩ else U
  have hw : (fun i : Fin m => w i) = w₀ := by funext i; simp [w]
  rw [← hw] at hw₀ ⊢
  obtain ⟨hend, hpos⟩ := (isPath_ofFn c m w 0).1 hw₀
  have hcount := run_count w m fun i hi => (hpos i hi).1
  have hinf : (Set.ofPred (wStart w)).Infinite := by
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    have : wStart w (B + m + 1) := Or.inl (by simp [w])
    have : B + m + 1 ≤ B := hB (show B + m + 1 ∈ Set.ofPred (wStart w) from this)
    omega
  let l : ℕ → ℕ := fun i => Nat.nth (wStart w) (Nat.count (wEnd w) i)
  have hlle : ∀ i ≤ m, l i ≤ i := fun i hi =>
    Nat.lt_succ_iff.1 (Nat.nth_lt_of_lt_count (by
      have := hcount i hi; rw [Nat.succ_eq_add_one]; omega))
  have hlmono : Monotone l := (Nat.nth_monotone hinf).comp (Nat.count_monotone _)
  let a : Fin (m + 1) → ℕ := fun i => i - l i
  have hLa : ∀ i ≤ m, L a i = l i := by
    intro i hi
    have h1 := hlle i hi
    have h2 := L_of_lt a ⟨i, by omega⟩
    change L a i = i - (i - l i) at h2
    omega
  have ha : a ∈ DP (m + 1) := by
    refine mem_DP.2 ⟨fun i => Nat.sub_le _ _, fun i j hij => ?_⟩
    have h1 := hlle i (by omega)
    have h2 := hlle j (by omega)
    have h3 := hlmono (show (i : ℕ) ≤ j by omega)
    change (j : ℕ) - l j ≤ i - l i + 1
    omega
  refine ⟨a, ha, ?_⟩
  funext ⟨v, hv⟩
  have hE : IsEnd a v ↔ wEnd w v := by
    unfold IsEnd
    rw [hLa v hv.le, hLa (v + 1) hv]
    refine (Nat.nth_lt_nth hinf).trans ?_
    exact Nat.count_lt_count_succ_iff
  have hS : IsStart a (v + 1) ↔ wStart w (v + 1) := by
    constructor
    · rintro ⟨j, hj, hjv⟩
      rw [hLa j (by omega)] at hjv
      rw [← hjv]
      exact Nat.nth_mem_of_infinite hinf _
    · intro h
      have h1 : Nat.count (wStart w) (v + 1) < Nat.count (wStart w) (m + 1) :=
        Nat.count_strict_mono h (by omega)
      have h2 := hcount m le_rfl
      obtain ⟨j, h3, h4⟩ := exists_count_eq (wEnd w) (Nat.count (wStart w) (v + 1)) m (by omega)
      refine ⟨j, by omega, ?_⟩
      rw [hLa j h3]
      change Nat.nth (wStart w) (Nat.count (wEnd w) j) = v + 1
      rw [h4]
      exact Nat.nth_count h
  change word a v = w v
  unfold word
  simp only [hE, hS, wEnd, wStart]
  cases w v <;> simp

/-! ### The polynomials -/

open Polynomial

lemma mem_paths (c : Bool) (w : Fin m → Step) :
    w ∈ paths c m ↔ IsPath c 0 (List.ofFn w) := by simp [paths]

theorem Pnest_eq (m : ℕ) :
    (Pnest (m + 1)).map (Nat.castRingHom ℚ) = PnestULC.pnest false (m + 1) := by
  rw [Pnest, ite_eq_right (Nat.succ_ne_zero m), Polynomial.map_sum, PnestULC.pnest,
    Nat.add_sub_cancel]
  refine Finset.sum_bij (fun a _ => phi a) (fun a ha => ?_) (fun a ha b hb h => phi_injOn ha hb h)
    (fun w hw => ?_) (fun a ha => ?_)
  · exact (mem_paths _ _).2 (phi_isPath ha false (by simp))
  · obtain ⟨a, ha, h⟩ := phi_surj false w ((mem_paths _ _).1 hw)
    exact ⟨a, ha, h⟩
  · rw [Polynomial.map_pow, map_X, pnest_eq_height ha]

-- `PnestC` filters with the classical decidability instance.
attribute [-instance] SimpleGraph.instDecidableConnected in
theorem PnestC_eq (m : ℕ) :
    (PnestC (m + 1)).map (Nat.castRingHom ℚ) = PnestULC.pnest true (m + 1) := by
  classical
  rw [PnestC, ite_eq_right (Nat.succ_ne_zero m), Polynomial.map_sum, PnestULC.pnest,
    Nat.add_sub_cancel]
  refine Finset.sum_bij (fun a _ => phi a) (fun a ha => ?_)
    (fun a ha b hb h => phi_injOn (mem_filter.1 ha).1 (mem_filter.1 hb).1 h)
    (fun w hw => ?_) (fun a ha => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 ha
    exact (mem_paths _ _).2 (phi_isPath h1 true fun _ => h2)
  · have hw' := (mem_paths _ _).1 hw
    obtain ⟨a, ha, h⟩ := phi_surj true w hw'
    exact ⟨a, mem_filter.2 ⟨ha, connected_of_phi ha (h ▸ hw')⟩, h⟩
  · rw [Polynomial.map_pow, map_X, pnest_eq_height (mem_filter.1 ha).1]

end UIG
