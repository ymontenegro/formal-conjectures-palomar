module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Logic.Relation

/-!
Lema extraído de R1.H3 de OMA, @zebramaster, PR 395635, Apache-2.0.
Se adaptaron los imports y se aisló el lema para relaciones binarias.
-/

@[expose] public section

namespace FinanceDV
open scoped Classical
variable {α : Type}

/-- Un paseo dirigido cerrado en una relación bipartita contiene un ciclo
alternante sin cuerdas. El segundo emparejamiento usa el sucesor cíclico. -/
lemma exists_shortest_chordless_cycle_of_transGen
    {A B : Set α} {R : α → α → Prop}
    (hdisj : Disjoint A B)
    (hbip : ∀ u v, R u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hcyc : ∃ x, Relation.TransGen R x x) :
    ∃ (k : ℕ) (hk : 0 < k) (a b : Fin k → α),
      Function.Injective a ∧ Function.Injective b ∧
      (∀ t, a t ∈ A) ∧ (∀ t, b t ∈ B) ∧
      (∀ s t : Fin k, R (a t) (b s) ↔ s = t) ∧
      (∀ s t : Fin k, R (b ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩) (a t) ↔ s = t) := by
  let IsCycle : ℕ → Prop := fun k =>
    ∃ (hk : 0 < k) (a b : Fin k → α),
      (∀ t, a t ∈ A) ∧ (∀ t, b t ∈ B) ∧
      (∀ t, R (a t) (b t)) ∧
      (∀ t, R (b ⟨(t.val + 1) % k, Nat.mod_lt _ hk⟩) (a t))
  have hwalk : ∀ u v, Relation.TransGen R u v →
      ∃ l : List α, l ≠ [] ∧
        (∀ i (hi : i < l.length),
          R (l[i]'hi) (if h : i + 1 < l.length then l[i + 1]'h else v)) ∧
        (∀ h0 : 0 < l.length, l[0]'h0 = u) := by
    intro u v huv
    induction huv with
    | single h =>
      refine ⟨[u], by simp, ?_, fun _ => by simp⟩
      intro i hi
      have : i = 0 := by simp at hi; omega
      subst this; simpa using h
    | @tail b c _ hbc ih =>
      obtain ⟨l, hne, hstep, hhead⟩ := ih
      refine ⟨l ++ [b], by simp, ?_, ?_⟩
      · intro i hi
        by_cases hlt : i < l.length
        · have h1 := hstep i hlt
          have hget : (l ++ [b])[i]'hi = l[i]'hlt := List.getElem_append_left hlt
          rw [hget]
          by_cases hlt1 : i + 1 < l.length
          · have hlt1' : i + 1 < (l ++ [b]).length := by simp; omega
            rw [dite_eq_left hlt1', List.getElem_append_left hlt1]
            rwa [dite_eq_left hlt1] at h1
          · have heq : i + 1 = l.length := by omega
            have hlt1' : i + 1 < (l ++ [b]).length := by simp; omega
            rw [dite_eq_left hlt1']
            have hget2 : (l ++ [b])[i + 1]'hlt1' = b := by
              rw [List.getElem_append_right (by omega)]; simp [heq]
            rw [hget2]
            rwa [dite_eq_right hlt1] at h1
        · have heq : i = l.length := by simp at hi; omega
          have hget : (l ++ [b])[i]'hi = b := by
            rw [List.getElem_append_right (by omega)]; simp [heq]
          have hnot : ¬ (i + 1 < (l ++ [b]).length) := by simp; omega
          rw [hget, dite_eq_right hnot]
          exact hbc
      · intro _
        have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
        rw [List.getElem_append_left hpos]; exact hhead hpos
  have hex : ∃ k, IsCycle k := by
    obtain ⟨x, hx⟩ := hcyc
    obtain ⟨w, hw_ne, hw_step, hw_head⟩ := hwalk x x hx
    have hL_pos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
    have hwrap : ∀ i (hi : i < w.length),
        R (w[i]'hi) (w[(i + 1) % w.length]'(Nat.mod_lt _ hL_pos)) := by
      intro i hi
      have h := hw_step i hi
      by_cases hlt : i + 1 < w.length
      · rw [dite_eq_left hlt] at h
        have hmod : (i + 1) % w.length = i + 1 := Nat.mod_eq_of_lt hlt
        simpa [hmod] using h
      · rw [dite_eq_right hlt] at h
        have hmod : (i + 1) % w.length = 0 := by
          rw [show i + 1 = w.length by omega, Nat.mod_self]
        simpa [hmod, hw_head hL_pos] using h
    have hnot_self : ∀ u, ¬ R u u := by
      intro u hu
      rcases hbip u u hu with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · exact Set.disjoint_left.mp hdisj hA hB
      · exact Set.disjoint_left.mp hdisj hA hB
    have hL_ge2 : 2 ≤ w.length := by
      by_contra hlt
      have h1 : w.length = 1 := by omega
      have := hwrap 0 hL_pos
      have hmod : (0 + 1) % w.length = 0 := by rw [h1]
      simp only [hmod] at this
      exact hnot_self _ this
    have halt : ∀ i (hi : i < w.length),
        (w[i]'hi ∈ A ↔ w[0]'hL_pos ∈ A) ↔ i % 2 = 0 := by
      intro i hi
      induction i with
      | zero => simp
      | succ n ih =>
        have hn : n < w.length := by omega
        have hih := ih hn
        have hstep_n := hwrap n hn
        have hmod_n : (n + 1) % w.length = n + 1 := Nat.mod_eq_of_lt hi
        simp only [hmod_n] at hstep_n
        rcases hbip (w[n]'hn) (w[n + 1]'hi) hstep_n with ⟨hA, hB⟩ | ⟨hB, hA⟩
        · have hnotA : w[n + 1]'hi ∉ A := fun h => Set.disjoint_left.mp hdisj h hB
          have hn_even : (w[0]'hL_pos ∈ A) ↔ n % 2 = 0 := by simpa [hA] using hih
          constructor
          · intro h; simp only [hnotA, false_iff] at h
            have : ¬ (n % 2 = 0) := fun he => h (hn_even.mpr he); omega
          · intro h; simp only [hnotA, false_iff]
            intro h0; have := hn_even.mp h0; omega
        · have hnotA : w[n]'hn ∉ A := fun h => Set.disjoint_left.mp hdisj h hB
          have hn_odd : ¬ (w[0]'hL_pos ∈ A) ↔ n % 2 = 0 := by simpa [hnotA] using hih
          constructor
          · intro h; simp only [hA, true_iff] at h
            have : ¬ (n % 2 = 0) := fun he => hn_odd.mpr he h; omega
          · intro h; simp only [hA, true_iff]
            by_contra h0; have := hn_odd.mp h0; omega
    have hL_even : w.length % 2 = 0 := by
      have hlast := hwrap (w.length - 1) (by omega)
      have hmod0 : (w.length - 1 + 1) % w.length = 0 := by
        rw [show w.length - 1 + 1 = w.length by omega, Nat.mod_self]
      simp only [hmod0] at hlast
      have hp := halt (w.length - 1) (by omega)
      rcases hbip (w[w.length - 1]'(by omega)) (w[0]'hL_pos) hlast with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · have hnotA : w[0]'hL_pos ∉ A := fun h => Set.disjoint_left.mp hdisj h hB
        have : (w.length - 1) % 2 ≠ 0 := fun h0 => hnotA ((hp.mpr h0).mp hA)
        omega
      · have hnotA : w[w.length - 1]'(by omega) ∉ A := fun h => Set.disjoint_left.mp hdisj h hB
        have : (w.length - 1) % 2 ≠ 0 := fun h0 => hnotA ((hp.mpr h0).mpr hA)
        omega
    let k := w.length / 2
    have hk : 0 < k := by omega
    have h2k : 2 * k = w.length := by omega
    let shift0 : ℕ := if w[0]'hL_pos ∈ A then 0 else 1
    let g : ℕ → α := fun i => w[(i + shift0) % w.length]'(Nat.mod_lt _ hL_pos)
    have hg_step : ∀ i, R (g i) (g (i + 1)) := by
      intro i
      have h := hwrap ((i + shift0) % w.length) (Nat.mod_lt _ hL_pos)
      have hidx : ((i + shift0) % w.length + 1) % w.length = (i + 1 + shift0) % w.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      simpa [g, hidx] using h
    have hg_mod : ∀ i, g (i + 2 * k) = g i := by
      intro i
      have hidx : (i + 2 * k + shift0) % w.length = (i + shift0) % w.length := by
        rw [h2k, show i + w.length + shift0 = (i + shift0) + w.length by omega, Nat.add_mod_right]
      simp only [g, hidx]
    have hg_A : ∀ t : Fin k, g (2 * t.val) ∈ A := by
      intro t
      have hlt : (2 * t.val + shift0) % w.length < w.length := Nat.mod_lt _ hL_pos
      have hidx_eq : ((2 * t.val + shift0) % w.length) % 2 = shift0 := by
        have ht := t.isLt
        dsimp [shift0]
        split_ifs with h0
        · rw [Nat.add_zero, Nat.mod_eq_of_lt (show 2 * t.val < w.length by omega)]; omega
        · rw [Nat.mod_eq_of_lt (show 2 * t.val + 1 < w.length by omega)]; omega
      have h := halt ((2 * t.val + shift0) % w.length) hlt
      by_cases h0 : w[0]'hL_pos ∈ A
      · have he : ((2 * t.val + shift0) % w.length) % 2 = 0 := by simpa [shift0, h0] using hidx_eq
        exact (h.mpr he).mpr h0
      · have ho : ((2 * t.val + shift0) % w.length) % 2 ≠ 0 := by simpa [shift0, h0] using hidx_eq
        by_contra hnA
        exact ho (h.mp (by dsimp [g] at hnA; exact ⟨fun ha => absurd ha hnA, fun ha => absurd ha h0⟩))
    have hg_B : ∀ t : Fin k, g (2 * t.val + 1) ∈ B := by
      intro t
      rcases hbip (g (2 * t.val)) (g (2 * t.val + 1)) (hg_step (2 * t.val)) with ⟨_, hB⟩ | ⟨hB, _⟩
      · exact hB
      · exact absurd (hg_A t) (fun hA => Set.disjoint_left.mp hdisj hA hB)
    refine ⟨k, hk,
      fun t => g (2 * (k - 1 - t.val)),
      fun t => g (2 * (k - 1 - t.val) + 1),
      fun t => hg_A ⟨k - 1 - t.val, by omega⟩,
      fun t => hg_B ⟨k - 1 - t.val, by omega⟩,
      fun t => hg_step (2 * (k - 1 - t.val)),
      ?_⟩
    intro t
    have ht := t.isLt
    by_cases hlast : t.val + 1 < k
    · have hm : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt hlast
      have hstep := hg_step (2 * (k - 1 - (t.val + 1)) + 1)
      have h1 : 2 * (k - 1 - (t.val + 1)) + 1 + 1 = 2 * (k - 1 - t.val) := by omega
      rw [h1] at hstep
      simpa [hm] using hstep
    · have heq : t.val + 1 = k := by omega
      have hm : (t.val + 1) % k = 0 := by rw [heq, Nat.mod_self]
      have hstep := hg_step (2 * (k - 1) + 1)
      have h1 : 2 * (k - 1) + 1 + 1 = 0 + 2 * k := by omega
      rw [h1, hg_mod] at hstep
      have h2 : k - 1 - t.val = 0 := by omega
      have h3 : k - 1 - 0 = k - 1 := by omega
      simpa [hm, h2, h3] using hstep
  classical
  let k := Nat.find hex
  obtain ⟨hk, a, b, haA, hbB, hab_R, hba_R⟩ := Nat.find_spec hex
  have hmin_k : ∀ m < k, ¬ IsCycle m := fun m hm => Nat.find_min hex hm
  have hdist_lt_k : ∀ s t : Fin k, s ≠ t →
      let m := if s.val ≤ t.val then t.val - s.val else t.val + k - s.val
      0 < m ∧ m < k ∧ (s.val + m) % k = t.val := by
    intro s t hne
    have hs := s.isLt; have ht := t.isLt
    have hval_ne : s.val ≠ t.val := fun h => hne (Fin.ext h)
    dsimp only
    split_ifs with hle
    · refine ⟨by omega, by omega, ?_⟩
      rw [show s.val + (t.val - s.val) = t.val by omega, Nat.mod_eq_of_lt ht]
    · refine ⟨by omega, by omega, ?_⟩
      rw [show s.val + (t.val + k - s.val) = t.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  have h_idx_step : ∀ (s r m : ℕ), r + 1 < m →
      ((s + r) % k + 1) % k = (s + (r + 1) % m) % k := by
    intro s r m hr
    rw [Nat.mod_eq_of_lt hr, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have h_idx_last : ∀ (s r m : ℕ) (t : Fin k), r + 1 = m → (s + m) % k = t.val →
      ((s + r) % k + 1) % k = t.val := by
    intro s r m t hr hst
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, hr, hst]
  have ha_inj : Function.Injective a := by
    intro s t heq
    by_contra hne
    obtain ⟨hm, hmlt, hst⟩ := hdist_lt_k s t hne
    let m := if s.val ≤ t.val then t.val - s.val else t.val + k - s.val
    apply hmin_k m hmlt
    refine ⟨hm,
      fun r => a ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩,
      fun r => b ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩,
      fun r => haA _, fun r => hbB _, fun r => hab_R _, ?_⟩
    intro r
    by_cases hlast : r.val + 1 < m
    · have hfin : (⟨((s.val + 1 + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
          ⟨(s.val + 1 + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ :=
        Fin.ext (h_idx_step (s.val + 1) r.val m hlast)
      have h := hba_R ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩
      dsimp only
      rwa [hfin] at h
    · have hrm : r.val + 1 = m := by have := r.isLt; omega
      have hfin0 : (⟨(s.val + 1 + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ : Fin k) =
          ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩ := by
        ext; dsimp; rw [hrm, Nat.mod_self, Nat.add_zero]
      have hfin_end : (⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = t := by
        ext; dsimp; rw [show s.val + 1 + r.val = s.val + m by omega, hst]
      dsimp only
      rw [hfin0, hfin_end, ← heq]
      exact hba_R s
  have hb_inj : Function.Injective b := by
    intro s t heq
    by_contra hne
    obtain ⟨hm, hmlt, hst⟩ := hdist_lt_k s t hne
    let m := if s.val ≤ t.val then t.val - s.val else t.val + k - s.val
    apply hmin_k m hmlt
    refine ⟨hm,
      fun r => a ⟨(s.val + r.val) % k, Nat.mod_lt _ hk⟩,
      fun r => b ⟨(s.val + r.val) % k, Nat.mod_lt _ hk⟩,
      fun r => haA _, fun r => hbB _, fun r => hab_R _, ?_⟩
    intro r
    by_cases hlast : r.val + 1 < m
    · have hfin : (⟨((s.val + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
          ⟨(s.val + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ :=
        Fin.ext (h_idx_step s.val r.val m hlast)
      have h := hba_R ⟨(s.val + r.val) % k, Nat.mod_lt _ hk⟩
      dsimp only
      rwa [hfin] at h
    · have hrm : r.val + 1 = m := by have := r.isLt; omega
      have hfin0 : (⟨(s.val + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ : Fin k) = s := by
        ext; dsimp; rw [hrm, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt s.isLt]
      have hfin1 : (⟨((s.val + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = t :=
        Fin.ext (h_idx_last s.val r.val m t hrm hst)
      dsimp only
      rw [hfin0, heq, ← hfin1]
      exact hba_R ⟨(s.val + r.val) % k, Nat.mod_lt _ hk⟩
  have hmatch1 : ∀ s t : Fin k, R (a t) (b s) ↔ s = t := by
    intro s t
    constructor
    · intro hR
      by_contra hne
      obtain ⟨hm, hmlt, hts⟩ := hdist_lt_k t s (Ne.symm hne)
      let m := if t.val ≤ s.val then s.val - t.val else s.val + k - t.val
      apply hmin_k m hmlt
      refine ⟨hm,
        fun r => a ⟨(t.val + r.val) % k, Nat.mod_lt _ hk⟩,
      (fun r => if r.val = 0 then b s else b ⟨(t.val + r.val) % k, Nat.mod_lt _ hk⟩),
        fun r => haA _,
        fun r => by dsimp only; split_ifs <;> exact hbB _,
        ?_, ?_⟩
      · intro r
        by_cases h0 : r.val = 0
        · simp only [h0, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt t.isLt]
          exact hR
        · simp only [h0, ↓reduceIte]; exact hab_R _
      · intro r
        by_cases hlast : r.val + 1 < m
        · have hne0 : (r.val + 1) % m ≠ 0 := by rw [Nat.mod_eq_of_lt hlast]; omega
          simp only [hne0, ↓reduceIte]
          have hfin : (⟨((t.val + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
              ⟨(t.val + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ :=
            Fin.ext (h_idx_step t.val r.val m hlast)
          have := hba_R ⟨(t.val + r.val) % k, Nat.mod_lt _ hk⟩
          rwa [hfin] at this
        · have hrm : r.val + 1 = m := by have := r.isLt; omega
          have h0 : (r.val + 1) % m = 0 := by rw [hrm, Nat.mod_self]
          simp only [h0, ↓reduceIte]
          have hfin1 : (⟨((t.val + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = s :=
            Fin.ext (h_idx_last t.val r.val m s hrm hts)
          have := hba_R ⟨(t.val + r.val) % k, Nat.mod_lt _ hk⟩
          rwa [hfin1] at this
    · rintro rfl; exact hab_R s
  have hmatch2 : ∀ s t : Fin k,
      R (b ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩) (a t) ↔ s = t := by
    intro s t
    constructor
    · intro hR
      by_contra hne
      obtain ⟨hm, hmlt, hst⟩ := hdist_lt_k s t hne
      let m := if s.val ≤ t.val then t.val - s.val else t.val + k - s.val
      apply hmin_k m hmlt
      refine ⟨hm,
        fun r => a ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩,
        fun r => b ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩,
        fun r => haA _, fun r => hbB _, fun r => hab_R _, ?_⟩
      intro r
      by_cases hlast : r.val + 1 < m
      · have hfin : (⟨((s.val + 1 + r.val) % k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
            ⟨(s.val + 1 + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ :=
          Fin.ext (h_idx_step (s.val + 1) r.val m hlast)
        have := hba_R ⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩
        rwa [hfin] at this
      · have hrm : r.val + 1 = m := by have := r.isLt; omega
        have hfin0 : (⟨(s.val + 1 + (r.val + 1) % m) % k, Nat.mod_lt _ hk⟩ : Fin k) =
            ⟨(s.val + 1) % k, Nat.mod_lt _ hk⟩ := by
          ext; dsimp; rw [hrm, Nat.mod_self, Nat.add_zero]
        have hfin_end : (⟨(s.val + 1 + r.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = t := by
          ext; dsimp; rw [show s.val + 1 + r.val = s.val + m by omega, hst]
        dsimp only
        rw [hfin0, hfin_end]
        exact hR
    · rintro rfl; exact hba_R s
  exact ⟨k, hk, a, b, ha_inj, hb_inj, haA, hbB, hmatch1, hmatch2⟩

end FinanceDV
