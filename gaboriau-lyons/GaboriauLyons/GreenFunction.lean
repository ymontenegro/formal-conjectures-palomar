/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.SpectralGap
public import GaboriauLyons.Steps

@[expose] public section

/-!
# The Green function and the weight

For a symmetric probability of full support on a nonamenable group, the Markov operator on `ℓ²` is a
strict contraction (the direction of Kesten's criterion that we need). The convolution powers then
decay exponentially, and their sums give the kernel `G` and the weight `w`.
-/

open Set Filter Topology
open scoped ENNReal

namespace GaboriauLyons
variable {Γ : Type*} [Group Γ]

local notation "H" => lp (fun _ : Γ => ℝ) 2

/-- The Markov operator of `ν`. -/
noncomputable def markov (ν : Γ → ℝ) (g : H) : H := ∑' s, ν s • tr s g

lemma summable_markov {ν : Γ → ℝ} (hν : ∀ s, 0 ≤ ν s) (h1 : Summable ν) (g : H) :
    Summable fun s => ν s • tr s g := by
  refine Summable.of_norm ?_
  simp only [norm_smul, norm_tr, Real.norm_eq_abs, abs_of_nonneg (hν _)]
  exact h1.mul_right _

lemma tr_one (g : H) : tr 1 g = g := by
  ext x; simp

lemma tr_smul (s : Γ) (c : ℝ) (g : H) : tr s (c • g) = c • tr s g := by
  ext x; simp

lemma markov_smul (ν : Γ → ℝ) (c : ℝ) (g : H) : markov ν (c • g) = c • markov ν g := by
  unfold markov
  simp only [tr_smul, smul_comm _ c]
  exact tsum_const_smul'' c

/-- The Markov operator is a strict contraction, by uniform convexity. -/
theorem exists_contraction [Countable Γ] (hna : ¬ Amenable Γ) {ν : Γ → ℝ}
    (hν : ∀ s, 0 < ν s) (h1 : HasSum ν 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ g : H, ‖markov ν g‖ ≤ r * ‖g‖ := by
  classical
  obtain ⟨S, d, hd, hS⟩ := exists_gap hna
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image (insert 1 S) ν ⟨1, by simp⟩
  set a := ν m
  have ha : 0 < a := hν m
  set q := √(4 - d ^ 2)
  have hq : q < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [sq_nonneg d, pow_pos hd 2]
  have hr : 1 - a * (2 - q) < 1 := by nlinarith
  refine ⟨max (1 / 2) (1 - a * (2 - q)), by positivity, max_lt (by norm_num) hr, ?_⟩
  have key : ∀ g : H, ‖g‖ = 1 → ‖markov ν g‖ ≤ 1 - a * (2 - q) := by
    intro g hg
    obtain ⟨s, hs, hds⟩ := hS g hg
    have hs1 : s ≠ 1 := by
      rintro rfl; rw [tr_one, sub_self, norm_zero] at hds; linarith
    have hpar : ‖g + tr s g‖ ≤ q := by
      have := parallelogram_law_with_norm ℝ (tr s g) g
      rw [norm_tr, hg] at this
      refine Real.le_sqrt_of_sq_le ?_
      rw [add_comm]
      nlinarith [norm_nonneg (tr s g - g)]
    let δ : Γ → ℝ := fun t => (if t = 1 then a else 0) + (if t = s then a else 0)
    have hδ : HasSum δ (a + a) := (hasSum_ite_eq 1 a).add (hasSum_ite_eq s a)
    have hδ0 : ∀ t, 0 ≤ δ t := fun t => by simp only [δ]; split_ifs <;> positivity
    have hle : ∀ t, 0 ≤ ν t - δ t := by
      intro t
      simp only [δ]
      by_cases h : t = 1
      · subst h; simpa [hs1.symm] using hm 1 (by simp)
      · by_cases h' : t = s
        · subst h'; simpa [h] using hm t (by simp [hs])
        · simpa [h, h'] using (hν t).le
    have e1 : ∑' t, δ t • tr t g = a • (g + tr s g) := by
      have : HasSum (fun t => δ t • tr t g) (a • g + a • tr s g) := by
        have h2 : (fun t => δ t • tr t g) =
            fun t => (if t = 1 then a • g else 0) + (if t = s then a • tr s g else 0) := by
          funext t
          simp only [δ, add_smul]
          congr 1 <;> split_ifs with h <;> simp [h, tr_one]
        rw [h2]; exact (hasSum_ite_eq 1 _).add (hasSum_ite_eq s _)
      rw [this.tsum_eq, smul_add]
    have hsub : HasSum (fun t => ν t - δ t) (1 - (a + a)) := h1.sub hδ
    have e2 : markov ν g = ∑' t, (ν t - δ t) • tr t g + a • (g + tr s g) := by
      rw [← e1, ← (summable_markov hle hsub.summable g).tsum_add
        (summable_markov hδ0 hδ.summable g)]
      unfold markov
      exact tsum_congr fun t => by rw [← add_smul, sub_add_cancel]
    have e3 : ‖∑' t, (ν t - δ t) • tr t g‖ ≤ 1 - (a + a) := by
      refine tsum_of_norm_bounded hsub fun t => ?_
      rw [norm_smul, norm_tr, hg, mul_one, Real.norm_eq_abs, abs_of_nonneg (hle t)]
    calc _ ≤ (1 - (a + a)) + a * q := by
            rw [e2]
            refine (norm_add_le _ _).trans (add_le_add e3 ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
            gcongr
      _ = _ := by ring
  intro g
  rcases eq_or_ne g 0 with rfl | hg
  · have : markov ν (0 : H) = 0 := by simpa using markov_smul ν 0 (0 : H)
    simp [this]
  · have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
    have := key (‖g‖⁻¹ • g) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    rw [markov_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (by positivity)] at this
    calc _ ≤ _ := this
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

section conv

/-- Convolution on `Γ`. -/
noncomputable def cnv (f h : Γ → ℝ≥0∞) (u : Γ) : ℝ≥0∞ := ∑' s, f s * h (s⁻¹ * u)

open Classical in
/-- Convolution powers. -/
noncomputable def pw (p : Γ → ℝ≥0∞) : ℕ → Γ → ℝ≥0∞
  | 0 => fun u => if u = 1 then 1 else 0
  | n + 1 => cnv p (pw p n)

lemma cnv_assoc (f g h : Γ → ℝ≥0∞) : cnv (cnv f g) h = cnv f (cnv g h) := by
  funext u
  simp only [cnv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun t => ?_
  rw [← (Equiv.mulLeft t).tsum_eq]
  refine tsum_congr fun s => ?_
  simp [mul_assoc]

lemma one_cnv (p f : Γ → ℝ≥0∞) : cnv (pw p 0) f = f := by
  funext u
  rw [cnv, tsum_eq_single 1 (fun b hb => by simp [pw, hb])]
  simp [pw]

lemma cnv_one (p f : Γ → ℝ≥0∞) : cnv f (pw p 0) = f := by
  funext u
  rw [cnv, tsum_eq_single u (fun b hb => by simp [pw, inv_mul_eq_one, hb])]
  simp [pw]

lemma pw_add (p : Γ → ℝ≥0∞) (n m : ℕ) : cnv (pw p n) (pw p m) = pw p (n + m) := by
  induction n with
  | zero => rw [one_cnv, zero_add]
  | succ n ih => rw [Nat.succ_add]; simp only [pw]; rw [cnv_assoc, ih]

lemma pw_symm {p : Γ → ℝ≥0∞} (hp : ∀ g, p g⁻¹ = p g) (n : ℕ) (u : Γ) :
    pw p n u⁻¹ = pw p n u := by
  induction n generalizing u with
  | zero => by_cases h : u = 1 <;> simp [pw, h]
  | succ n ih =>
    have h1 : pw p (n + 1) u = cnv (pw p n) p u := by
      have h3 : pw p 1 = p := cnv_one p p
      rw [← pw_add p n 1, h3]
    rw [h1]
    simp only [pw, cnv]
    rw [← (Equiv.mulLeft u⁻¹).tsum_eq]
    refine tsum_congr fun s => ?_
    have e1 : ((Equiv.mulLeft u⁻¹) s)⁻¹ * u⁻¹ = s⁻¹ := by simp
    have e2 : p ((Equiv.mulLeft u⁻¹) s) = p (s⁻¹ * u) := by rw [← hp]; simp
    rw [e1, e2, ih, mul_comm]

lemma tsum_pw {p : Γ → ℝ≥0∞} (hp : ∑' g, p g = 1) (n : ℕ) : ∑' u, pw p n u = 1 := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    simp only [pw, cnv]
    rw [tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    have : ∀ s : Γ, ∑' u, pw p n (s⁻¹ * u) = 1 := fun s => by
      rw [← ih]; exact (Equiv.mulLeft s⁻¹).tsum_eq (pw p n)
    simp [this, hp]

end conv

lemma markov_apply {ν : Γ → ℝ} (hν : ∀ s, 0 ≤ ν s) (h1 : Summable ν) (g : H) (u : Γ) :
    HasSum (fun s => ν s * g (s⁻¹ * u)) (markov ν g u) := by
  let ev : H →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun g => g u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    (fun g => by simpa using lp.norm_apply_le_norm (by norm_num) g u)
  exact ev.hasSum (summable_markov hν h1 g).hasSum

/-- Uniform exponential decay of the convolution powers. -/
theorem pw_le {ν : Γ → ℝ} (hν : ∀ s, 0 ≤ ν s) (h1 : Summable ν) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ g : H, ‖markov ν g‖ ≤ r * ‖g‖) (n : ℕ) (u : Γ) :
    pw (fun s => ENNReal.ofReal (ν s)) n u ≤ ENNReal.ofReal (r ^ n) := by
  classical
  have : ∃ g : H, ‖g‖ ≤ r ^ n ∧
      ∀ u, 0 ≤ g u ∧ pw (fun s => ENNReal.ofReal (ν s)) n u = ENNReal.ofReal (g u) := by
    induction n with
    | zero =>
      refine ⟨lp.single 2 1 1, by rw [lp.norm_single (by norm_num)]; simp, fun u => ?_⟩
      by_cases h : u = 1
      · subst h; simp [pw]
      · simp [pw, h]
    | succ n ih =>
      obtain ⟨g, hg, hu⟩ := ih
      refine ⟨markov ν g, (hr g).trans (by rw [pow_succ']; gcongr), fun u => ?_⟩
      have h := markov_apply hν h1 g u
      have h0 : ∀ s, 0 ≤ ν s * g (s⁻¹ * u) := fun s => mul_nonneg (hν s) (hu _).1
      refine ⟨h.nonneg h0, ?_⟩
      rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h0 h.summable]
      simp only [pw, cnv]
      exact tsum_congr fun s => by rw [(hu _).2, ENNReal.ofReal_mul (hν s)]
  obtain ⟨g, hg, hu⟩ := this
  rw [(hu u).2]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hg)
  exact (le_abs_self _).trans (by simpa using lp.norm_apply_le_norm (by norm_num) g u)

/-- There is a symmetric probability of full support. -/
lemma exists_symm_prob [Countable Γ] :
    ∃ ν : Γ → ℝ, (∀ s, 0 < ν s) ∧ (∀ s, ν s⁻¹ = ν s) ∧ HasSum ν 1 := by
  obtain ⟨e⟩ := nonempty_encodable Γ
  let c : Γ → ℝ := fun g => (1 / 2 : ℝ) ^ Encodable.encode g
  have hc : Summable c := summable_geometric_two_encode
  have hc' : Summable fun g => c g⁻¹ := (Equiv.inv Γ).summable_iff.2 hc
  have hpos : ∀ g, 0 < c g + c g⁻¹ := fun g => by positivity
  have hS := hc.add hc'
  have hT : 0 < ∑' g, (c g + c g⁻¹) := hS.tsum_pos (fun g => (hpos g).le) 1 (hpos 1)
  refine ⟨fun g => (c g + c g⁻¹) / ∑' g, (c g + c g⁻¹), fun g => div_pos (hpos g) hT,
    fun g => by simp only [inv_inv, add_comm], ?_⟩
  have := hS.hasSum.div_const (∑' g, (c g + c g⁻¹))
  rwa [div_self hT.ne'] at this

/-- A countable nonamenable group has a symmetric kernel `G` of infinite mass and a positive finite
weight `w` with `∑ G(s) w(su) ≤ C w(u)`. -/
theorem exists_green_weight [Countable Γ] (hna : ¬ Amenable Γ) :
    ∃ (G w : Γ → ℝ≥0∞) (C : ℝ≥0∞), C ≠ ⊤ ∧ (∀ g, G g⁻¹ = G g) ∧ (∀ g, G g ≠ 0 ∧ G g ≠ ⊤) ∧
      ∑' g, G g = ⊤ ∧ (∀ u, w u ≠ 0 ∧ w u ≠ ⊤) ∧ ∀ u, ∑' s, G s * w (s * u) ≤ C * w u := by
  obtain ⟨ν, hν, hsymm, h1⟩ := exists_symm_prob (Γ := Γ)
  obtain ⟨r, hr0, hr1, hr⟩ := exists_contraction hna hν h1
  set p : Γ → ℝ≥0∞ := fun s => ENNReal.ofReal (ν s) with hp
  have hps : ∀ g, p g⁻¹ = p g := fun g => by simp [hp, hsymm]
  have hp1 : ∑' g, p g = 1 := by
    rw [hp, ← ENNReal.ofReal_tsum_of_nonneg (fun s => (hν s).le) h1.summable, h1.tsum_eq,
      ENNReal.ofReal_one]
  have hb := pw_le (fun s => (hν s).le) h1.summable hr0.le hr
  let R : ℝ := 2 / (1 + r)
  have hR1 : 1 < R := by rw [one_lt_div (by positivity)]; linarith
  have hRr : R * r < 1 := by
    simp only [R]; rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  let ρ : ℝ≥0∞ := ENNReal.ofReal R
  have hρ1 : 1 < ρ := by simpa [ρ] using hR1
  have hρt : ρ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hρ1).ne'
  let w : Γ → ℝ≥0∞ := fun u => ∑' n, ρ ^ n * pw p n u
  let G : Γ → ℝ≥0∞ := fun u => ∑' n, pw p n u
  have hwt : ∀ u, w u ≠ ⊤ := by
    intro u
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n =>
      show ρ ^ n * pw p n u ≤ (ENNReal.ofReal (R * r)) ^ n from ?_)
    · rw [ENNReal.tsum_geometric]
      refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
      simpa using hRr
    · calc _ ≤ ρ ^ n * ENNReal.ofReal (r ^ n) := by gcongr; exact hb n u
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_pow hr0.le]
  have hGw : ∀ u, G u ≤ w u := fun u => tsum_le_tsum fun n =>
    le_mul_of_one_le_left bot_le (one_le_pow₀ hρ1.le)
  have hG0 : ∀ u, G u ≠ 0 := by
    intro u h
    have h2 := (tsum_eq_zero_iff.1 h) 1
    have h3 : pw p 1 u = p u := congrFun (cnv_one p p) u
    rw [h3] at h2
    exact absurd h2 (by simpa [hp] using hν u)
  refine ⟨G, w, (1 - ρ⁻¹)⁻¹, ?_, fun g => tsum_congr fun n => pw_symm hps n g,
    fun g => ⟨hG0 g, ne_top_of_le_ne_top (hwt g) (hGw g)⟩, ?_,
    fun u => ⟨fun h => hG0 u (le_bot_iff.1 ((hGw u).trans_eq h)), hwt u⟩, fun u => ?_⟩
  · exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.inv_lt_one.2 hρ1)).ne'
  · simp only [G]
    rw [tsum_comm]
    simp only [tsum_pw hp1]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  · have hGs : ∀ g, G g⁻¹ = G g := fun g => tsum_congr fun n => pw_symm hps n g
    calc ∑' s, G s * w (s * u) = ∑' s, G s * w (s⁻¹ * u) := by
          rw [← (Equiv.inv Γ).tsum_eq]
          exact tsum_congr fun s => by simp [hGs]
      _ = ∑' s, ∑' n, ∑' m, ρ ^ m * (pw p n s * pw p m (s⁻¹ * u)) := by
          refine tsum_congr fun s => ?_
          simp only [G, w]
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun n => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun m => by ring
      _ = ∑' n, ∑' m, ρ ^ m * pw p (n + m) u := by
          rw [tsum_comm]
          refine tsum_congr fun n => ?_
          rw [tsum_comm]
          refine tsum_congr fun m => ?_
          rw [ENNReal.tsum_mul_left, ← pw_add]; rfl
      _ ≤ ∑' n : ℕ, (ρ⁻¹) ^ n * w u := by
          refine tsum_le_tsum fun n => ?_
          calc _ = (ρ⁻¹) ^ n * ∑' m, ρ ^ (n + m) * pw p (n + m) u := by
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun m => ?_
                rw [← mul_assoc, pow_add, ← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel hρ0 hρt,
                  one_pow, one_mul]
            _ ≤ _ := by
                gcongr
                exact tsum_comp_le_tsum_of_injective (add_right_injective n)
                  fun k => ρ ^ k * pw p k u
      _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

theorem greenWeight : GreenWeightStatement := by
  intro Γ _ _ hna
  obtain ⟨G, w, C, hC, hsymm, hG, hinf, hw, h⟩ := exists_green_weight hna
  exact ⟨G, w, C, hC, fun s => (hG s).2, hsymm, hinf, hw, h⟩

end GaboriauLyons
