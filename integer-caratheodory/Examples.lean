module

public import Statement

/-! # Pruebas del enunciado en dimensión uno y en el cono trivial -/

@[expose] public section

namespace CFS.Examples

def ray (b : Bool) : Unit → ℤ := fun _ => if b then 1 else 0

lemma mem_ray (x : Unit → ℝ) : InRealCone ray x ↔ 0 ≤ x () := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [Fintype.sum_bool, Pi.smul_apply, ray] using hy true
  · intro hx
    refine ⟨fun _ => x (), fun _ => hx, ?_⟩
    ext j
    cases j
    simp [Pi.smul_apply, ray]

lemma ray_pointed : ConePointed ray := by
  intro x hx hx'
  have h := (mem_ray _).mp hx
  have h' := (mem_ray _).mp hx'
  ext j
  cases j
  exact le_antisymm (neg_nonneg.mp h') h

lemma ray_hilbert : IsHilbertBasis ray := by
  intro w hw
  have h : 0 ≤ w () := by simpa using (mem_ray _).mp hw
  refine ⟨fun b => if b then (w ()).toNat else 0, ?_⟩
  ext j
  cases j
  simp [ray, nsmul_eq_mul, Int.toNat_of_nonneg h]

lemma ray_dim : coneDim ray = 1 := by
  have hr : Set.range (realVec ∘ ray) = insert 0 ({1} : Set (Unit → ℝ)) := by
    have h0 : realVec (ray false) = 0 := by ext; simp [ray]
    have h1 : realVec (ray true) = 1 := by ext; simp [ray]
    ext x
    simp [h0, h1]
  rw [coneDim, hr, Submodule.span_insert_zero, finrank_span_singleton (by simp)]

/-- El cero en la familia hace ilimitada la suma de coeficientes sin restringir. -/
example (t : ℝ) (ht : 0 ≤ t) :
    ∃ y : Bool → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i • realVec (ray i)) = 0 ∧
      (∑ i, y i) = t := by
  refine ⟨fun b => if b then 0 else t, fun b => ?_, ?_, ?_⟩
  · cases b <;> simp [ht]
  · ext; simp [Pi.smul_apply, ray]
  · simp

/-- El origen tiene una representación de soporte vacío incluso con cota uno. -/
example : ∃ y : Bool → ℕ, (∑ i, y i • ray i = 0) ∧
    (Finset.univ.filter (fun i => y i ≠ 0)).card = 0 :=
  ⟨0, by simp, by simp⟩

/-- Multiplicidad diez, un solo índice. -/
example : ∃ y : Bool → ℕ, (∑ i, y i • ray i = fun _ => (10 : ℤ)) ∧
    (Finset.univ.filter (fun i => y i ≠ 0)).card ≤ 2 * coneDim ray - 1 := by
  refine ⟨fun b => if b then 10 else 0, ?_, ?_⟩
  · ext; simp [ray]
  · rw [ray_dim]; decide

example : coneDim (fun _ : Bool => (0 : Unit → ℤ)) = 0 := by
  simp [coneDim, Function.comp_def]

end CFS.Examples
