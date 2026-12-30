/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.Assembly

@[expose] public section

/-!
# An explicit family

`Rₙ = ∏_{j<100} a·b^{mₙ+j}` and `kₙ = n+2`, where `mₙ` grows recursively. A common factor of length
at least `2mₙ+200` contains two consecutive letters `a`, and the distance between them determines
the relator and the position. The family satisfies `ClassicalData` and `Scales`.
-/
noncomputable section
namespace LacunaryHyperbolic

open Relators Assembly Filter Topology
namespace Family

/-! ## Blocks -/

/-- Start of the block `J`. -/
def st (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | J + 1 => st m J + (m + J + 1)

def bl (e : ℕ) : Word := (0, true) :: List.replicate e (1, true)

def pw (m : ℕ) : ℕ → Word
  | 0 => []
  | J + 1 => pw m J ++ bl (m + J)

theorem st_eq (m J : ℕ) : 2 * st m J = 2 * J * m + J * (J + 1) := by
  induction J with
  | zero => simp [st]
  | succ J ih => rw [st, mul_add, ih]; ring

theorem st_mono (m : ℕ) : StrictMono (st m) := strictMono_nat_of_lt_succ fun J ↦ by rw [st]; omega

theorem pw_length (m J : ℕ) : (pw m J).length = st m J := by
  induction J with
  | zero => rfl
  | succ J ih => simp [pw, st, ih, bl]

theorem pw_true (m J : ℕ) : ∀ a ∈ pw m J, a.2 = true := by
  induction J with
  | zero => simp [pw]
  | succ J ih =>
    intro a ha
    simp only [pw, bl, List.mem_append, List.mem_cons, List.mem_replicate] at ha
    rcases ha with h | rfl | ⟨-, rfl⟩
    · exact ih a h
    · rfl
    · rfl

theorem pw_a (m J t : ℕ) (ht : t < (pw m J).length) :
    ((pw m J)[t]).1 = 0 ↔ ∃ j < J, t = st m j := by
  induction J with
  | zero => simp [pw] at ht
  | succ J ih =>
    simp only [pw]
    rcases lt_or_ge t (pw m J).length with h | h
    · rw [List.getElem_append_left h, ih h]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rw [pw_length] at h
        exact ⟨j, (st_mono m).lt_iff_lt.mp h, rfl⟩
    · rw [List.getElem_append_right h]
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · have : t - (pw m J).length = 0 := by omega
        simp only [this, bl, List.getElem_cons_zero, true_iff]
        exact ⟨J, by omega, by rw [← h', pw_length]⟩
      · obtain ⟨u, hu⟩ : ∃ u, t - (pw m J).length = u + 1 := ⟨t - (pw m J).length - 1, by omega⟩
        simp only [hu, bl, List.getElem_cons_succ, List.getElem_replicate]
        constructor
        · intro h0; exact absurd h0 (by decide)
        · rintro ⟨j, hj, rfl⟩
          rw [pw_length] at h'
          have := (st_mono m).lt_iff_lt.mp h'; omega

/-! ## The cyclic word -/

@[irreducible] def W (m : ℕ) : Word := pw m 100

theorem W_length (m : ℕ) : (W m).length = 100 * m + 5050 := by
  have := st_eq m 100; unfold W; rw [pw_length]; omega

theorem W_pos (m : ℕ) : 0 < (W m).length := by have := W_length m; omega

/-- The letter at the cyclic position `t` is `a`. -/
def IsA (m t : ℕ) : Prop := ∃ j < 100, t % (100 * m + 5050) = st m j

theorem W_a (m t : ℕ) : ((W m)[t % (W m).length]'(Nat.mod_lt t (W_pos m))).1 = 0 ↔
    IsA m t := by
  have h := pw_a m 100 (t % (W m).length) (by have := Nat.mod_lt t (W_pos m); unfold W at this ⊢; exact this)
  have h' : (W m) = pw m 100 := by unfold W; rfl
  simp only [h'] at h ⊢
  refine h.trans ?_
  rw [← h']
  unfold IsA; rw [W_length]

theorem st100 (m : ℕ) : st m 100 = 100 * m + 5050 := by have := st_eq m 100; omega

/-- After the `j`-th letter `a`, the next one is at distance exactly `m+j+1`. -/
theorem gap (m t j : ℕ) (hj : j < 100) (ht : t % (100 * m + 5050) = st m j) :
    IsA m (t + (m + j + 1)) ∧ ∀ g, 0 < g → g < m + j + 1 → ¬ IsA m (t + g) := by
  have h1 : st m (j + 1) = st m j + (m + j + 1) := rfl
  have h2 : st m (j + 1) ≤ 100 * m + 5050 := by
    rw [← st100]; exact (st_mono m).monotone (by omega)
  constructor
  · rcases Nat.lt_or_ge (j + 1) 100 with h | h
    · refine ⟨j + 1, h, ?_⟩
      have h3 : st m (j + 1) < 100 * m + 5050 := by rw [← st100]; exact st_mono m h
      rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : m + j + 1 < 100 * m + 5050),
        Nat.mod_eq_of_lt (by omega)]; omega
    · refine ⟨0, by omega, ?_⟩
      have h3 : st m (j + 1) = 100 * m + 5050 := by rw [← st100]; congr 1; omega
      rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : m + j + 1 < 100 * m + 5050),
        show st m j + (m + j + 1) = 100 * m + 5050 by omega, Nat.mod_self]; rfl
  · rintro g h0 hg ⟨i, hi, he⟩
    rw [Nat.add_mod, ht, Nat.mod_eq_of_lt (by omega : g < 100 * m + 5050),
      Nat.mod_eq_of_lt (by omega)] at he
    have h3 : j < i := (st_mono m).lt_iff_lt.mp (by omega)
    have h4 : i < j + 1 := (st_mono m).lt_iff_lt.mp (by omega)
    omega

/-- There is a letter `a` among any `m+100` consecutive positions. -/
theorem exists_a (m t : ℕ) : ∃ x ≤ m + 99, IsA m (t + x) := by
  have hr : t % (100 * m + 5050) < 100 * m + 5050 := Nat.mod_lt _ (by omega)
  have hex : ∃ J, t % (100 * m + 5050) < st m J := ⟨100, by rw [st100]; exact hr⟩
  classical
  obtain ⟨J, hJ, hmin⟩ : ∃ J, t % (100 * m + 5050) < st m J ∧
      ∀ i < J, ¬ t % (100 * m + 5050) < st m i := ⟨Nat.find hex, Nat.find_spec hex,
        fun i hi ↦ Nat.find_min hex hi⟩
  have hJ100 : J ≤ 100 := by
    by_contra h; exact hmin 100 (by omega) (by rw [st100]; exact hr)
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := by
    cases J with
    | zero => simp [st] at hJ
    | succ j => exact ⟨j, rfl⟩
  have h1 := hmin j (by omega)
  have h2 : st m (j + 1) = st m j + (m + j + 1) := rfl
  by_cases he : t % (100 * m + 5050) = st m j
  · exact ⟨0, by omega, j, by omega, he⟩
  · set u := t % (100 * m + 5050)
    refine ⟨st m (j + 1) - u, by omega, ?_⟩
    have h3 : t + (st m (j + 1) - u) ≡ st m (j + 1) [MOD 100 * m + 5050] := by
      have : t ≡ u [MOD 100 * m + 5050] := (Nat.mod_modEq _ _).symm
      have := this.add_right (st m (j + 1) - u)
      rwa [show u + (st m (j + 1) - u) = st m (j + 1) by omega] at this
    rcases Nat.lt_or_ge (j + 1) 100 with h | h
    · refine ⟨j + 1, h, ?_⟩
      rw [h3, Nat.mod_eq_of_lt]; rw [← st100]; exact st_mono m h
    · refine ⟨0, by omega, ?_⟩
      rw [h3, show j + 1 = 100 by omega, st100, Nat.mod_self]; rfl

/-- Two equal long windows are the same occurrence. -/
theorem windows (m m' : ℕ) (hm : m = m' ∨ m + 100 ≤ m' ∨ m' + 100 ≤ m) (i i' L : ℕ)
    (hL : 2 * m + 200 ≤ L) (h : ∀ k < L, IsA m (i + k) ↔ IsA m' (i' + k)) :
    m = m' ∧ i ≡ i' [MOD 100 * m + 5050] := by
  obtain ⟨x, hx, ha⟩ := exists_a m i
  have ha' := (h x (by omega)).mp ha
  obtain ⟨j, hj, he⟩ := ha
  obtain ⟨j', hj', he'⟩ := ha'
  obtain ⟨g1, g2⟩ := gap m _ j hj he
  obtain ⟨g1', g2'⟩ := gap m' _ j' hj' he'
  have hg : m + j + 1 = m' + j' + 1 := by
    rcases lt_trichotomy (m + j + 1) (m' + j' + 1) with hl | hl | hl
    · refine absurd ?_ (g2' (m + j + 1) (by omega) hl)
      rw [add_assoc]; exact (h _ (by omega)).mp (by rw [← add_assoc]; exact g1)
    · exact hl
    · refine absurd ?_ (g2 (m' + j' + 1) (by omega) hl)
      rw [add_assoc]; exact (h _ (by omega)).mpr (by rw [← add_assoc]; exact g1')
  obtain rfl : m = m' := by omega
  obtain rfl : j = j' := by omega
  exact ⟨rfl, Nat.ModEq.add_right_cancel' x (he.trans he'.symm)⟩

/-! ## Occurrences in rotations -/

theorem prefix_a (m i : ℕ) (p : Word) (hp : p <+: (W m).rotate i) (k : ℕ) (hk : k < p.length) :
    (p[k]).1 = 0 ↔ IsA m (i + k) := by
  have hl := hp.length_le
  rw [List.length_rotate] at hl
  rw [hp.getElem hk, List.getElem_rotate, ← W_a]
  simp only [add_comm k i]

theorem forward (m m' : ℕ) (hm : m = m' ∨ m + 100 ≤ m' ∨ m' + 100 ≤ m) (i i' : ℕ) (p : Word)
    (h : p <+: (W m).rotate i) (h' : p <+: (W m').rotate i') (hL : 2 * m + 200 ≤ p.length) :
    m = m' ∧ i ≡ i' [MOD 100 * m + 5050] :=
  windows m m' hm i i' p.length hL fun k hk ↦
    (prefix_a m i p h k hk).symm.trans (prefix_a m' i' p h' k hk)

/-- A prefix of a rotation of the inverse, read backwards. -/
theorem backward (w p : Word) (i : ℕ) (hi : i < w.length)
    (h : p <+: (FreeGroup.invRev w).rotate i) :
    FreeGroup.invRev p <+: w.rotate (w.length - i + (w.length - p.length)) := by
  have h1 : (FreeGroup.invRev w).rotate i = FreeGroup.invRev (w.rotate (w.length - i)) := by
    simp only [FreeGroup.invRev]
    rw [List.rotate_reverse, List.length_map, Nat.mod_eq_of_lt hi, List.map_rotate]
  rw [h1] at h
  obtain ⟨q, hq⟩ := h
  have h2 : w.rotate (w.length - i) = FreeGroup.invRev q ++ FreeGroup.invRev p := by
    rw [← FreeGroup.invRev_append, hq, FreeGroup.invRev_invRev]
  have h3 : (FreeGroup.invRev q).length = w.length - p.length := by
    have := congrArg List.length hq
    simp at this; simp; omega
  rw [← List.rotate_rotate, h2, ← h3, List.rotate_append_length_eq]
  exact List.prefix_append _ _

theorem invRev_false (w : Word) (h : ∀ a ∈ w, a.2 = true) : ∀ a ∈ FreeGroup.invRev w, a.2 = false := by
  intro a ha
  simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  simp [h b hb]

theorem classical (m : ℕ → ℕ) (hm : ∀ i j, i < j → m i + 100 ≤ m j) :
    ClassicalData fun n ↦ W (m n) := by
  have hsep : ∀ n n', m n = m n' ∨ m n + 100 ≤ m n' ∨ m n' + 100 ≤ m n := by
    intro n n'
    rcases lt_trichotomy n n' with h | rfl | h
    · exact .inr (.inl (hm _ _ h))
    · exact .inl rfl
    · exact .inr (.inr (hm _ _ h))
  have hinj : ∀ n n', m n = m n' → n = n' := by
    intro n n' h
    rcases lt_trichotomy n n' with h' | h' | h'
    · have := hm _ _ h'; omega
    · exact h'
    · have := hm _ _ h'; omega
  have hW : ∀ n, ∀ a ∈ W (m n), a.2 = true := fun n ↦ by unfold W; exact pw_true _ _
  refine ⟨fun n ↦ ⟨by simp only [W_length]; omega, fun i ↦ ?_⟩, ?_⟩
  · have : ∀ a ∈ (W (m n)).rotate i, a.2 = true := fun a ha ↦ hW n a (List.mem_rotate.mp ha)
    rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
    intro k hk _
    rw [this _ (List.getElem_mem _), this _ (List.getElem_mem _)]
  · intro n n' b c i j hi hj hne p hp hp'
    simp only at hi hj hp hp' ⊢
    rw [W_length] at hi hj ⊢
    by_contra hlt
    have hbig : 2 * m n + 200 ≤ p.length := by omega
    have hpos : 0 < p.length := by omega
    have hmem := List.getElem_mem hpos
    cases b <;> cases c <;> simp only [oriented, Bool.false_eq_true, ite_true, ite_false] at hp hp'
    · have h1 := backward _ _ _ (by rw [W_length]; exact hi) hp
      have h2 := backward _ _ _ (by rw [W_length]; exact hj) hp'
      obtain ⟨he, hmod⟩ := forward _ _ (hsep n n') _ _ _ h1 h2 (by simpa using hbig)
      obtain rfl := hinj _ _ he
      have hl := hp.length_le
      rw [List.length_rotate, FreeGroup.invRev_length, W_length] at hl
      rw [W_length] at hmod
      have h3 := Nat.ModEq.add_right_cancel' _ hmod
      have h4 : i = j := by
        have h5 := (Nat.ModEq.add_right i h3).add_right j
        have e1 : 100 * m n + 5050 - i + i + j = j + (100 * m n + 5050) := by omega
        have e2 : 100 * m n + 5050 - j + i + j = i + (100 * m n + 5050) := by omega
        rw [e1, e2] at h5
        have h6 : j % (100 * m n + 5050) = i % (100 * m n + 5050) := by
          simpa [Nat.ModEq] using h5
        rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h6; exact h6.symm
      exact hne (by rw [h4])
    · have h1 := invRev_false _ (hW n) _ (List.mem_rotate.mp (hp.subset hmem))
      have h2 := hW n' _ (List.mem_rotate.mp (hp'.subset hmem))
      rw [h1] at h2; exact absurd h2 (by decide)
    · have h1 := invRev_false _ (hW n') _ (List.mem_rotate.mp (hp'.subset hmem))
      have h2 := hW n _ (List.mem_rotate.mp (hp.subset hmem))
      rw [h1] at h2; exact absurd h2 (by decide)
    · obtain ⟨he, hmod⟩ := forward _ _ (hsep n n') _ _ _ hp hp' hbig
      obtain rfl := hinj _ _ he
      have h6 : i % (100 * m n + 5050) = j % (100 * m n + 5050) := hmod
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h6
      exact hne (by rw [h6])

/-! ## Growth -/

/-- The pair `(mₙ, ∑_{i<n} kᵢ rᵢ)`. -/
def sq : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let S := (sq n).2 + (n + 2) * (100 * (sq n).1 + 5050)
    ((sq n).1 + 100 + (n + 1) * S, S)

def ms (n : ℕ) : ℕ := (sq n).1
def R (n : ℕ) : Word := W (ms n)

theorem ms_step (n : ℕ) : ms n + 100 ≤ ms (n + 1) := by
  change _ ≤ (sq n).1 + 100 + _; exact Nat.le_add_right _ _

theorem ms_sep : ∀ i j, i < j → ms i + 100 ≤ ms j := by
  intro i j h
  exact (ms_step i).trans (monotone_nat_of_le_succ (fun n ↦ by have := ms_step n; omega) h)

theorem R_length (n : ℕ) : (R n).length = 100 * ms n + 5050 := W_length _

theorem sum_eq (n : ℕ) : ∑ i ∈ Finset.range n, esc R (· + 2) i = ((sq n).2 : ℝ) := by
  induction n with
  | zero => simp [sq]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, esc, rl, R_length]
    simp only [sq, ms]; push_cast; ring

theorem familyExists : FamilyExists := by
  have hR : ClassicalData R := classical ms ms_sep
  refine ⟨R, (· + 2), hR, fun n ↦ by simp, tendsto_add_atTop_nat 2,
    fun _ _ h ↦ Nat.add_le_add_right h 2, ?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [R_length, R_length]; have := ms_step n; omega
  · intro n; rw [R_length]; omega
  · rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [sum_eq]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · rw [sum_eq, div_le_div_iff₀ (rl_pos hR _) (by positivity), one_mul, rl, R_length]
      have : (sq (n + 1)).2 * (n + 1) ≤ 100 * ms (n + 1) + 5050 := by
        have : ms (n + 1) = ms n + 100 + (n + 1) * (sq (n + 1)).2 := rfl
        rw [this]; nlinarith
      exact_mod_cast this

end Family

end LacunaryHyperbolic
