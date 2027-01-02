module

public import GraphChallenge
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Dualidad débil y elección de una clique que toca todos los óptimos -/

@[expose] public section
namespace CFS.Graph
open Finset

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {w : V → ℕ} {c : Finset V → ℕ} {Q I : Finset V} {k : ℕ}

/-- Número de vértices comunes. -/
def hits (Q I : Finset V) : ℕ := ∑ v ∈ I, indicator Q v

lemma hits_le_one (hQ : G.IsClique (Q : Set V)) (hI : G.IsIndepSet (I : Set V)) :
    hits Q I ≤ 1 := by
  have he : hits Q I = (I ∩ Q).card := by
    simp [hits, indicator]
  rw [he, card_le_one]
  intro a ha b hb
  obtain ⟨haI, haQ⟩ := mem_inter.mp ha
  obtain ⟨hbI, hbQ⟩ := mem_inter.mp hb
  exact Classical.byContradiction fun h => hI haI hbI h (hQ haQ hbQ h)

lemma hits_pos {v : V} (hvI : v ∈ I) (hvQ : v ∈ Q) : 0 < hits Q I := by
  have h := single_le_sum (f := indicator Q) (fun _ _ => Nat.zero_le _) hvI
  change 1 ≤ ∑ x ∈ I, indicator Q x
  rwa [show indicator Q v = 1 by simp [indicator, hvQ]] at h

lemma hits_zero (h : ∀ v ∈ I, v ∉ Q) : hits Q I = 0 :=
  sum_eq_zero fun v hv => by simp [indicator, h v hv]

/-- Un testigo del máximo entre los conjuntos independientes. -/
def Best (G : SimpleGraph V) (w : V → ℕ) (k : ℕ) (I : Finset V) : Prop :=
  G.IsIndepSet (I : Set V) ∧ ∑ v ∈ I, w v = k

structure Maximum (G : SimpleGraph V) (w : V → ℕ) (k : ℕ) : Prop where
  bound : ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, w v ≤ k
  exists_best : ∃ I, Best G w k I

variable [Fintype V]

lemma maximum_exists (G : SimpleGraph V) (w : V → ℕ) : ∃ k, Maximum G w k := by
  classical
  let s := univ.filter fun I : Finset V => G.IsIndepSet (I : Set V)
  have hs : ∅ ∈ s := by simp [s, SimpleGraph.IsIndepSet]
  obtain ⟨I, hi, h⟩ := s.exists_max_image (fun I => ∑ v ∈ I, w v) ⟨_, hs⟩
  exact ⟨_, ⟨fun J hj => h J (mem_filter.mpr ⟨mem_univ _, hj⟩), ⟨I, (mem_filter.mp hi).2, rfl⟩⟩⟩

omit [DecidableEq V] [Fintype V] in
lemma Maximum.vertex_le (hm : Maximum G w k) (v : V) : w v ≤ k := by
  simpa using hm.bound {v} (by simp [SimpleGraph.IsIndepSet])

omit [DecidableEq V] [Fintype V] in
lemma Maximum.exists_pos (hm : Maximum G w k) (hk : 0 < k) : ∃ v, 0 < w v := by
  obtain ⟨I, _, hi⟩ := hm.exists_best
  by_contra! h
  have hz : ∑ v ∈ I, w v = 0 := sum_eq_zero fun v _ => Nat.eq_zero_of_le_zero (h v)
  exact hk.ne (hz.symm.trans hi)

lemma Covers.exists_at (hc : Covers G w c) {v : V} (hv : 0 < w v) :
    ∃ Q, c Q ≠ 0 ∧ v ∈ Q := by
  by_contra! h
  have hz : ∑ Q, c Q * indicator Q v = 0 := by
    apply sum_eq_zero
    intro Q _
    by_cases hQ : c Q = 0
    · simp [hQ]
    · simp [indicator, h Q hQ]
  exact (hv.trans_le (hc.covers v)).ne hz.symm

private lemma Covers.double_count (hc : Covers G w c) (I : Finset V) :
    ∑ v ∈ I, w v ≤ ∑ Q, c Q * hits Q I := by
  simp only [hits, mul_sum]
  rw [sum_comm]
  exact sum_le_sum (fun v _ => hc.covers v)

private lemma Covers.term_le (hc : Covers G w c) (hI : G.IsIndepSet (I : Set V))
    (Q : Finset V) : c Q * hits Q I ≤ c Q := by
  by_cases h : c Q = 0
  · simp [h]
  · simpa using Nat.mul_le_mul_left (c Q) (hits_le_one (hc.clique Q h) hI)

lemma Covers.weak_duality (hc : Covers G w c) (hI : G.IsIndepSet (I : Set V)) :
    ∑ v ∈ I, w v ≤ cost c :=
  (hc.double_count I).trans (sum_le_sum fun Q _ => hc.term_le hI Q)

/-- Si se alcanza la cota inferior, cada clique usada toca al conjunto independiente. -/
lemma Covers.tight (hc : Covers G w c) (hI : G.IsIndepSet (I : Set V))
    (he : cost c ≤ ∑ v ∈ I, w v) (hQ : c Q ≠ 0) : hits Q I = 1 := by
  have hle := fun R (_ : R ∈ univ) => hc.term_le hI R
  have eq := le_antisymm (sum_le_sum hle) (he.trans (hc.double_count I))
  have h := (sum_eq_sum_iff_of_le hle).mp eq Q (mem_univ Q)
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hQ) (by simpa using h)

/-- Paso de la inducción ponderada. Solo se necesita un cubrimiento óptimo
para un vector menor que difiere en una coordenada. -/
theorem transversal (hp : IsPerfect G) (hm : Maximum G w k) (hk : 0 < k)
    (ih : ∀ u : V → ℕ, (∑ v, u v) < ∑ v, w v →
      ∀ b, Maximum G u b → ∃ c, Covers G u c ∧ cost c = b) :
    ∃ Q : Finset V, G.IsClique (Q : Set V) ∧ ∀ I, Best G w k I → hits Q I = 1 := by
  by_cases h : ∃ v, 1 < w v
  · obtain ⟨v, hv⟩ := h
    let u (x : V) := if x = v then w x - 1 else w x
    have hu : ∀ x, u x ≤ w x := by intro x; unfold u; split <;> omega
    have hsm : (∑ x, u x) < ∑ x, w x := by
      apply sum_lt_sum (fun x _ => hu x)
      exact ⟨v, mem_univ _, by simp [u]; omega⟩
    obtain ⟨b, hb⟩ := maximum_exists G u
    obtain ⟨d, hd, he⟩ := ih u hsm b hb
    obtain ⟨Q, hQ, hvQ⟩ := hd.exists_at (v := v) (by simp [u]; omega)
    have hcl := hd.clique Q hQ
    refine ⟨Q, hcl, ?_⟩
    rintro I ⟨hi, hiw⟩
    by_cases hvI : v ∈ I
    · exact le_antisymm (hits_le_one hcl hi) (hits_pos hvI hvQ)
    · apply hd.tight hi _ hQ
      have heq : ∑ x ∈ I, u x = ∑ x ∈ I, w x := by
        apply sum_congr rfl
        intro x hx
        have hne : x ≠ v := fun e => hvI (e ▸ hx)
        simp [u, hne]
      obtain ⟨J, hj, hju⟩ := hb.exists_best
      rw [he, heq, hiw, ← hju]
      exact (sum_le_sum fun x _ => hu x).trans (hm.bound J hj)
  · push Not at h
    let U := univ.filter fun v => 0 < w v
    have hw : indicator U = w := by
      ext v
      simp [indicator, U]
      specialize h v
      split <;> omega
    obtain ⟨d, J, hd, _, hJU, hj, he⟩ := hp U
    rw [hw] at hd
    obtain ⟨v, hv⟩ := hm.exists_pos hk
    obtain ⟨Q, hQ, _⟩ := hd.exists_at hv
    have hwt : ∑ x ∈ J, w x = J.card := by
      rw [card_eq_sum_ones]
      apply sum_congr rfl
      intro x hx
      rw [← hw]
      simp [indicator, hJU hx]
    refine ⟨Q, hd.clique Q hQ, ?_⟩
    rintro I ⟨hi, hiw⟩
    apply hd.tight hi _ hQ
    rw [he, hiw, ← hwt]
    exact hm.bound J hj

end CFS.Graph
