module

public import Residual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Cubrimientos óptimos con pocas cliques distintas -/

@[expose] public section
noncomputable section
namespace CFS.Graph
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G : SimpleGraph V} {w u : V → ℕ} {k b : ℕ} {Q : Finset V}

/-- Espacio de vectores reales cuya suma sobre los conjuntos independientes
de peso máximo es la misma para todos ellos. -/
def flat (G : SimpleGraph V) (w : V → ℕ) (k : ℕ) : Submodule ℝ (V → ℝ) where
  carrier := {p | ∀ I J, Best G w k I → Best G w k J → ∑ v ∈ I, p v = ∑ v ∈ J, p v}
  zero_mem' := by intros I J _ _; simp
  add_mem' := by
    intro p q hp hq I J hi hj
    simp only [Pi.add_apply, sum_add_distrib, hp I J hi hj, hq I J hi hj]
  smul_mem' := by
    intro r p hp I J hi hj
    simp only [Pi.smul_apply, ← Finset.smul_sum, hp I J hi hj]

/-- La indicatriz de Q separa el nuevo óptimo de los anteriores. -/
private lemma drop_rank (hm : Maximum G w k)
    (ht : ∀ I, Best G w k I → hits Q I = 1)
    (hkeep : ∀ I, Best G w k I → Best G u b I)
    (hmiss : ∃ J, Best G u b J ∧ hits Q J = 0) :
    Module.finrank ℝ (flat G u b) < Module.finrank ℝ (flat G w k) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨fun _ h I J hi hj => h I J (hkeep I hi) (hkeep J hj), ?_⟩
  intro hle
  let p (v : V) : ℝ := indicator Q v
  have he (I : Finset V) : ∑ v ∈ I, p v = (hits Q I : ℝ) := by
    simp only [p, hits, Nat.cast_sum]
  have hp : p ∈ flat G w k := by
    intro I J hi hj
    rw [he, he, ht I hi, ht J hj]
  obtain ⟨I, hi⟩ := hm.exists_best
  obtain ⟨J, hj, hj0⟩ := hmiss
  have eq := (hle hp) I J (hkeep I hi) hj
  simp [he, ht I hi, hj0] at eq

/-- Sumar t copias de Q añade a lo más una clique distinta. -/
private lemma extend_cover (hQ : G.IsClique (Q : Set V)) {t : ℕ}
    (hcov : ∀ v, w v ≤ u v + t * indicator Q v)
    {c : Finset V → ℕ} (hc : Covers G u c) :
    ∃ d, Covers G w d ∧ cost d = cost c + t ∧ distinct d ≤ distinct c + 1 := by
  let d (R : Finset V) := c R + if Q = R then t else 0
  refine ⟨d, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro R hR
    by_cases hr : Q = R
    · exact hr ▸ hQ
    · exact hc.clique R (by simpa [d, hr] using hR)
  · intro v
    apply (hcov v).trans
    simp only [d, add_mul, sum_add_distrib, ite_mul, zero_mul, Fintype.sum_ite_eq]
    exact Nat.add_le_add_right (hc.covers v) _
  · simp [cost, d, sum_add_distrib]
  · have hs : univ.filter (fun R => d R ≠ 0) ⊆ insert Q (univ.filter fun R => c R ≠ 0) := by
      intro R hr
      by_cases h : Q = R
      · exact mem_insert.mpr (.inl h.symm)
      · exact mem_insert.mpr (.inr (by simpa [d, h] using hr))
    exact (card_le_card hs).trans (card_insert_le _ _)

/-- Se prueban simultáneamente la dualidad ponderada y la cota de soporte.
Las dos llamadas inductivas disminuyen la suma de pesos. -/
theorem sparse_cover (hp : IsPerfect G) (hm : Maximum G w k) :
    ∃ c, Covers G w c ∧ cost c = k ∧ distinct c ≤ Module.finrank ℝ (flat G w k) := by
  induction hn : (∑ v, w v) using Nat.strong_induction_on generalizing w k with
  | _ n ih =>
    have smaller (u : V → ℕ) (hu : (∑ v, u v) < ∑ v, w v) (b : ℕ) (hb : Maximum G u b) :=
      ih _ (hu.trans_eq hn) hb rfl
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst k
      refine ⟨0, ⟨by simp, ?_⟩, by simp [cost], by simp [distinct]⟩
      intro v
      simpa using hm.vertex_le v
    obtain ⟨Q, hQ, ht⟩ := transversal hp hm hk (by
      intro u hu b hb
      obtain ⟨c, hc, he, _⟩ := smaller u hu b hb
      exact ⟨c, hc, he⟩)
    obtain ⟨u, b, hu, hb, hmax, hkeep, hmiss, hcov⟩ := residual hm hQ ht
    have hr := drop_rank hm ht hkeep hmiss
    obtain ⟨c, hc, he, hs⟩ := smaller u hu b hmax
    obtain ⟨d, hd, hde, hds⟩ := extend_cover hQ hcov hc
    exact ⟨d, hd, by omega, by omega⟩

/-- Cook, Fonlupt y Schrijver, teorema 4. -/
theorem cook_fonlupt_schrijver_four (G : SimpleGraph V) (hp : IsPerfect G) (w : V → ℕ) :
    ∃ c, Covers G w c ∧ (∀ d, Covers G w d → cost c ≤ cost d) ∧ distinct c ≤ Fintype.card V := by
  obtain ⟨k, hm⟩ := maximum_exists G w
  obtain ⟨c, hc, he, hs⟩ := sparse_cover hp hm
  obtain ⟨I, hi, hiw⟩ := hm.exists_best
  refine ⟨c, hc, ?_, hs.trans ?_⟩
  · intro d hd
    rw [he, ← hiw]
    exact hd.weak_duality hi
  · simpa [Module.finrank_fintype_fun_eq_card] using (flat G w k).finrank_le

theorem solved_four : TheoremFour := @cook_fonlupt_schrijver_four

end CFS.Graph
