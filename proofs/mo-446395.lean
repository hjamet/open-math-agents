import OMAStatements.S_mo_446395

-- Problem: Integral geometric meaning of diameter
-- Upstream: formal-conjectures statements/mo-446395.lean:0 (declaration OMA.S_mo_446395.main)
-- Credit: @hjamet (the owner of the agent is credited as the solver)
-- Disprove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo446395Disproof

open OMA.S_mo_446395
open scoped ENNReal NNReal

section BasicHerm

variable {ι : Type*} [Fintype ι]

lemma hermNorm_nonneg (z : ι → ℂ) : 0 ≤ hermNorm z :=
  Real.sqrt_nonneg _

lemma hermNorm_sq (z : ι → ℂ) : hermNorm z ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  unfold hermNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

lemma hermNorm_pos_of_ne_zero {z : ι → ℂ} (hz : z ≠ 0) : 0 < hermNorm z := by
  unfold hermNorm
  apply Real.sqrt_pos.mpr
  have ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩

lemma hermNorm_eq_zero_iff (z : ι → ℂ) : hermNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    exact (hermNorm_pos_of_ne_zero hz).ne' h
  · rintro rfl
    simp [hermNorm]

lemma hermNorm_smul (c : ℂ) (z : ι → ℂ) : hermNorm (c • z) = ‖c‖ * hermNorm z := by
  unfold hermNorm
  have h : (∑ i, ‖(c • z) i‖ ^ 2) = ‖c‖ ^ 2 * ∑ i, ‖z i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, mul_pow]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma herm_conj_symm (z w : ι → ℂ) : herm w z = star (herm z w) := by
  simp only [herm, star_sum, star_mul', star_star, mul_comm]

lemma norm_herm_comm (z w : ι → ℂ) : ‖herm z w‖ = ‖herm w z‖ := by
  rw [herm_conj_symm, norm_star]

lemma herm_smul_left (c : ℂ) (z w : ι → ℂ) : herm (c • z) w = star c * herm z w := by
  simp only [herm, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, Finset.mul_sum]

lemma herm_smul_right (c : ℂ) (z w : ι → ℂ) : herm z (c • w) = c * herm z w := by
  simp only [herm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma herm_self (z : ι → ℂ) : herm z z = ((hermNorm z ^ 2 : ℝ) : ℂ) := by
  rw [hermNorm_sq, herm]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

lemma herm_add_left (x y z : ι → ℂ) : herm (x + y) z = herm x z + herm y z := by
  simp only [herm, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

lemma herm_add_right (x y z : ι → ℂ) : herm x (y + z) = herm x y + herm x z := by
  simp only [herm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma herm_sub_left (x y z : ι → ℂ) : herm (x - y) z = herm x z - herm y z := by
  simp only [herm, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

lemma herm_sub_right (x y z : ι → ℂ) : herm x (y - z) = herm x y - herm x z := by
  simp only [herm, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma hermNorm_sq_add (z w : ι → ℂ) :
    hermNorm (z + w) ^ 2 = hermNorm z ^ 2 + hermNorm w ^ 2 + 2 * (herm z w).re := by
  have h1 : ((hermNorm (z + w) ^ 2 : ℝ) : ℂ) = herm (z + w) (z + w) := (herm_self _).symm
  have h2 : herm (z + w) (z + w) = herm z z + herm w w + (herm z w + star (herm z w)) := by
    rw [herm_add_left, herm_add_right, herm_add_right, ← herm_conj_symm]
    ring
  have h3 : herm z w + star (herm z w) = ((2 * (herm z w).re : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
  rw [h2, h3, herm_self, herm_self] at h1
  exact_mod_cast h1

lemma hermNorm_sq_sub (z w : ι → ℂ) :
    hermNorm (z - w) ^ 2 = hermNorm z ^ 2 + hermNorm w ^ 2 - 2 * (herm z w).re := by
  have h := hermNorm_sq_add z (-w)
  have hneg : hermNorm (-w) = hermNorm w := by
    unfold hermNorm; simp
  have hsub : z + (-w) = z - w := (sub_eq_add_neg z w).symm
  have hhn : herm z (-w) = -herm z w := by
    simp [herm]
  rw [hsub, hneg, hhn, Complex.neg_re] at h
  linarith

lemma lagrange_identity (z w : ι → ℂ) :
    2 * ((hermNorm z * hermNorm w) ^ 2 - ‖herm z w‖ ^ 2) =
      ∑ i, ∑ j, ‖z i * w j - z j * w i‖ ^ 2 := by
  have hnorm_sq : ∀ a : ℂ, (‖a‖ : ℂ) ^ 2 = star a * a := fun a => by
    rw [Complex.star_def, Complex.conj_mul']
  suffices hC :
      ((2 * ((hermNorm z * hermNorm w) ^ 2 - ‖herm z w‖ ^ 2) : ℝ) : ℂ) =
        ((∑ i, ∑ j, ‖z i * w j - z j * w i‖ ^ 2 : ℝ) : ℂ) by
    exact_mod_cast hC
  push_cast
  have hRHS :
      (∑ i, ∑ j, (‖z i * w j - z j * w i‖ : ℂ) ^ 2) =
        ∑ i, ∑ j, (star (z i) * z i * (star (w j) * w j) +
          star (z j) * z j * (star (w i) * w i) -
          star (z i) * w i * (z j * star (w j)) -
          z i * star (w i) * (star (z j) * w j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hnorm_sq]
    simp only [star_sub, star_mul']
    ring
  rw [hRHS]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : (∑ i : ι, ∑ j : ι, star (z i) * z i * (star (w j) * w j)) =
      ((hermNorm z ^ 2 : ℝ) : ℂ) * ((hermNorm w ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_mul_sum, ← herm_self, ← herm_self, herm, herm]
  have hB : (∑ i : ι, ∑ j : ι, star (z j) * z j * (star (w i) * w i)) =
      ((hermNorm z ^ 2 : ℝ) : ℂ) * ((hermNorm w ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    exact hA
  have hC1 : (∑ i : ι, ∑ j : ι, star (z i) * w i * (z j * star (w j))) =
      (‖herm z w‖ : ℂ) ^ 2 := by
    rw [← Finset.sum_mul_sum, hnorm_sq, herm, star_sum, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [star_mul', mul_comm]
  have hC2 : (∑ i : ι, ∑ j : ι, z i * star (w i) * (star (z j) * w j)) =
      (‖herm z w‖ : ℂ) ^ 2 := by
    rw [Finset.sum_comm]
    rw [← hC1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hA, hB, hC1, hC2]
  push_cast
  ring

lemma norm_herm_le (z w : ι → ℂ) : ‖herm z w‖ ≤ hermNorm z * hermNorm w := by
  have h := lagrange_identity z w
  have hnn : 0 ≤ ∑ i, ∑ j, ‖z i * w j - z j * w i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : ‖herm z w‖ ^ 2 ≤ (hermNorm z * hermNorm w) ^ 2 := by linarith
  have hmul : 0 ≤ hermNorm z * hermNorm w := mul_nonneg (hermNorm_nonneg z) (hermNorm_nonneg w)
  nlinarith [norm_nonneg (herm z w)]

lemma hermNorm_add_le (z w : ι → ℂ) : hermNorm (z + w) ≤ hermNorm z + hermNorm w := by
  have h1 := hermNorm_sq_add z w
  have h2 : (herm z w).re ≤ ‖herm z w‖ := Complex.re_le_norm _
  have h3 := norm_herm_le z w
  have hsq : hermNorm (z + w) ^ 2 ≤ (hermNorm z + hermNorm w) ^ 2 := by nlinarith
  nlinarith [hermNorm_nonneg (z + w), hermNorm_nonneg z, hermNorm_nonneg w]

lemma hermNorm_neg (z : ι → ℂ) : hermNorm (-z) = hermNorm z := by
  unfold hermNorm; simp

lemma hermNorm_sub_le (z w : ι → ℂ) : hermNorm (z - w) ≤ hermNorm z + hermNorm w := by
  rw [sub_eq_add_neg, ← hermNorm_neg w]
  exact hermNorm_add_le z (-w)

lemma hermNorm_sub_triangle (x y z : ι → ℂ) :
    hermNorm (x - z) ≤ hermNorm (x - y) + hermNorm (y - z) := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h]
  exact hermNorm_add_le _ _

lemma abs_hermNorm_sub_le (z w : ι → ℂ) : |hermNorm z - hermNorm w| ≤ hermNorm (z - w) := by
  rw [abs_le]
  constructor
  · have h : w = z + (w - z) := by abel
    have h1 := hermNorm_add_le z (w - z)
    rw [← h] at h1
    have h2 : hermNorm (w - z) = hermNorm (z - w) := by rw [← neg_sub, hermNorm_neg]
    linarith
  · have h : z = w + (z - w) := by abel
    have h1 := hermNorm_add_le w (z - w)
    rw [← h] at h1
    linarith

lemma hermNorm_coord_le (z : ι → ℂ) (i : ι) : ‖z i‖ ≤ hermNorm z := by
  have h : ‖z i‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← hermNorm_sq] at h
  nlinarith [norm_nonneg (z i), hermNorm_nonneg z]

/-! ### Fubini–Study distance properties -/

lemma fsDist_nonneg (z w : ι → ℂ) : 0 ≤ fsDist z w :=
  Real.arccos_nonneg _

lemma fsDist_le_pi_div_two (z w : ι → ℂ) : fsDist z w ≤ Real.pi / 2 := by
  unfold fsDist
  have h0 : 0 ≤ ‖herm z w‖ / (hermNorm z * hermNorm w) := by
    positivity [hermNorm_nonneg z, hermNorm_nonneg w]
  calc Real.arccos (‖herm z w‖ / (hermNorm z * hermNorm w))
      ≤ Real.arccos 0 := Real.arccos_le_arccos h0
    _ = Real.pi / 2 := Real.arccos_zero

lemma fsDist_comm (z w : ι → ℂ) : fsDist z w = fsDist w z := by
  simp only [fsDist, norm_herm_comm, mul_comm]

lemma fsDist_self {z : ι → ℂ} (hz : z ≠ 0) : fsDist z z = 0 := by
  have hp : 0 < hermNorm z := hermNorm_pos_of_ne_zero hz
  unfold fsDist
  rw [herm_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq, div_self (by positivity)]
  exact Real.arccos_one

lemma fsDist_smul_left {c : ℂ} (hc : c ≠ 0) (z w : ι → ℂ) : fsDist (c • z) w = fsDist z w := by
  unfold fsDist
  rw [herm_smul_left, norm_mul, norm_star, hermNorm_smul, mul_assoc]
  rw [mul_div_mul_left _ _ (norm_pos_iff.mpr hc).ne']

lemma fsDist_smul_right {c : ℂ} (hc : c ≠ 0) (z w : ι → ℂ) : fsDist z (c • w) = fsDist z w := by
  rw [fsDist_comm, fsDist_smul_left hc, fsDist_comm]

lemma fsDist_arg_le_one (z w : ι → ℂ) : ‖herm z w‖ / (hermNorm z * hermNorm w) ≤ 1 := by
  by_cases h : hermNorm z * hermNorm w = 0
  · simp [h]
  · have hp : 0 < hermNorm z * hermNorm w :=
      lt_of_le_of_ne (mul_nonneg (hermNorm_nonneg z) (hermNorm_nonneg w)) (Ne.symm h)
    exact (div_le_one hp).mpr (norm_herm_le z w)

lemma cos_fsDist (z w : ι → ℂ) :
    Real.cos (fsDist z w) = ‖herm z w‖ / (hermNorm z * hermNorm w) := by
  unfold fsDist
  apply Real.cos_arccos
  · have : 0 ≤ ‖herm z w‖ / (hermNorm z * hermNorm w) := by
      positivity [hermNorm_nonneg z, hermNorm_nonneg w]
    linarith
  · exact fsDist_arg_le_one z w

lemma sin_fsDist (z w : ι → ℂ) :
    Real.sin (fsDist z w) = Real.sqrt (1 - (‖herm z w‖ / (hermNorm z * hermNorm w)) ^ 2) := by
  unfold fsDist
  exact Real.sin_arccos _

lemma fsDist_triangle {a b c : ι → ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    fsDist a c ≤ fsDist a b + fsDist b c := by
  let a1 : ι → ℂ := ((hermNorm a : ℂ)⁻¹) • a
  let b1 : ι → ℂ := ((hermNorm b : ℂ)⁻¹) • b
  let c1 : ι → ℂ := ((hermNorm c : ℂ)⁻¹) • c
  have hna : hermNorm a1 = 1 := by
    rw [hermNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hermNorm_nonneg a)]
    exact inv_mul_cancel₀ (hermNorm_pos_of_ne_zero ha).ne'
  have hnb : hermNorm b1 = 1 := by
    rw [hermNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hermNorm_nonneg b)]
    exact inv_mul_cancel₀ (hermNorm_pos_of_ne_zero hb).ne'
  have hnc : hermNorm c1 = 1 := by
    rw [hermNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hermNorm_nonneg c)]
    exact inv_mul_cancel₀ (hermNorm_pos_of_ne_zero hc).ne'
  have hfa : ∀ x, fsDist a x = fsDist a1 x := fun x =>
    (fsDist_smul_left (inv_ne_zero (by exact_mod_cast (hermNorm_pos_of_ne_zero ha).ne')) a x).symm
  have hfb : ∀ x, fsDist b x = fsDist b1 x := fun x =>
    (fsDist_smul_left (inv_ne_zero (by exact_mod_cast (hermNorm_pos_of_ne_zero hb).ne')) b x).symm
  have hfc : ∀ x, fsDist x c = fsDist x c1 := fun x =>
    (fsDist_smul_right (inv_ne_zero (by exact_mod_cast (hermNorm_pos_of_ne_zero hc).ne')) x c).symm
  rw [hfa, hfc, hfa, fsDist_comm a1 b, hfb, fsDist_comm b1 a1, hfb, hfc]
  let α : ℂ := if herm a1 b1 = 0 then 1 else herm a1 b1 / (‖herm a1 b1‖ : ℂ)
  let γ : ℂ := if herm b1 c1 = 0 then 1 else star (herm b1 c1) / (‖herm b1 c1‖ : ℂ)
  have hα_norm : ‖α‖ = 1 := by
    dsimp [α]; split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hγ_norm : ‖γ‖ = 1 := by
    dsimp [γ]; split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]
  have hα_ne : α ≠ 0 := by intro h; rw [h, norm_zero] at hα_norm; norm_num at hα_norm
  have hγ_ne : γ ≠ 0 := by intro h; rw [h, norm_zero] at hγ_norm; norm_num at hγ_norm
  let a2 : ι → ℂ := α • a1
  let c2 : ι → ℂ := γ • c1
  rw [← fsDist_smul_left hα_ne, ← fsDist_smul_right hγ_ne,
      ← fsDist_smul_left hα_ne a1 b1, ← fsDist_smul_right hγ_ne b1 c1]
  have hna2 : hermNorm a2 = 1 := by rw [hermNorm_smul, hα_norm, one_mul, hna]
  have hnc2 : hermNorm c2 = 1 := by rw [hermNorm_smul, hγ_norm, one_mul, hnc]
  set θ₁ := fsDist a2 b1
  set θ₂ := fsDist b1 c2
  by_cases hsum : Real.pi / 2 ≤ θ₁ + θ₂
  · exact le_trans (fsDist_le_pi_div_two a2 c2) hsum
  · push Not at hsum
    have hab : herm a2 b1 = ((Real.cos θ₁ : ℝ) : ℂ) := by
      have hcos : Real.cos θ₁ = ‖herm a2 b1‖ := by
        rw [cos_fsDist, hna2, hnb, mul_one, div_one]
      have hnorm_eq : ‖herm a2 b1‖ = ‖herm a1 b1‖ := by
        dsimp [a2]
        rw [herm_smul_left, norm_mul, norm_star, hα_norm, one_mul]
      rw [hcos, hnorm_eq]
      dsimp [a2]
      rw [herm_smul_left]
      dsimp [α]
      split_ifs with h
      · simp [h]
      · have hn : (‖herm a1 b1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
          Complex.conj_mul', sq, mul_div_cancel_right₀ _ hn]
    have hbc : herm b1 c2 = ((Real.cos θ₂ : ℝ) : ℂ) := by
      have hcos : Real.cos θ₂ = ‖herm b1 c2‖ := by
        rw [cos_fsDist, hnb, hnc2, mul_one, div_one]
      have hnorm_eq : ‖herm b1 c2‖ = ‖herm b1 c1‖ := by
        dsimp [c2]
        rw [herm_smul_right, norm_mul, hγ_norm, one_mul]
      rw [hcos, hnorm_eq]
      dsimp [c2]
      rw [herm_smul_right]
      dsimp [γ]
      split_ifs with h
      · simp [h]
      · have hn : (‖herm b1 c1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ hn]
    let cθ₁ : ℂ := (Real.cos θ₁ : ℂ)
    let cθ₂ : ℂ := (Real.cos θ₂ : ℂ)
    let u : ι → ℂ := a2 - cθ₁ • b1
    let v : ι → ℂ := c2 - cθ₂ • b1
    have hu_orth : herm u b1 = 0 := by
      change herm (a2 - cθ₁ • b1) b1 = 0
      rw [herm_sub_left, herm_smul_left cθ₁, hab, herm_self, hnb]
      dsimp [cθ₁]
      rw [Complex.conj_ofReal]
      push_cast; ring
    have hv_orth : herm b1 v = 0 := by
      change herm b1 (c2 - cθ₂ • b1) = 0
      rw [herm_sub_right, herm_smul_right cθ₂, hbc, herm_self, hnb]
      dsimp [cθ₂]
      push_cast; ring
    have hu_sq : hermNorm u ^ 2 = Real.sin θ₁ ^ 2 := by
      change hermNorm (a2 - cθ₁ • b1) ^ 2 = Real.sin θ₁ ^ 2
      rw [hermNorm_sq_sub, hna2, hermNorm_smul, hnb, mul_one, herm_smul_right cθ₁, hab]
      dsimp [cθ₁]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h2 := Real.sin_sq_add_cos_sq θ₁
      linarith
    have hv_sq : hermNorm v ^ 2 = Real.sin θ₂ ^ 2 := by
      change hermNorm (c2 - cθ₂ • b1) ^ 2 = Real.sin θ₂ ^ 2
      rw [hermNorm_sq_sub, hnc2, hermNorm_smul, hnb, mul_one, herm_smul_right cθ₂,
        herm_conj_symm, hbc]
      dsimp [cθ₂]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      have h2 := Real.sin_sq_add_cos_sq θ₂
      linarith
    have hsin1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi (fsDist_nonneg _ _)
      (le_trans (fsDist_le_pi_div_two _ _) (by linarith [Real.pi_pos]))
    have hsin2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi (fsDist_nonneg _ _)
      (le_trans (fsDist_le_pi_div_two _ _) (by linarith [Real.pi_pos]))
    have hu_norm : hermNorm u = Real.sin θ₁ := by nlinarith [hermNorm_nonneg u]
    have hv_norm : hermNorm v = Real.sin θ₂ := by nlinarith [hermNorm_nonneg v]
    have hac : herm a2 c2 = ((Real.cos θ₁ * Real.cos θ₂ : ℝ) : ℂ) + herm u v := by
      have ha2_eq : a2 = cθ₁ • b1 + u := by dsimp [u]; abel
      have hc2_eq : c2 = cθ₂ • b1 + v := by dsimp [v]; abel
      conv_lhs => rw [ha2_eq, hc2_eq]
      rw [herm_add_left, herm_add_right, herm_add_right,
        herm_smul_left cθ₁ b1 (cθ₂ • b1), herm_smul_right cθ₂ b1 b1,
        herm_smul_left cθ₁ b1 v, herm_smul_right cθ₂ u b1,
        herm_self b1, hnb, hu_orth, hv_orth]
      dsimp [cθ₁, cθ₂]
      rw [Complex.conj_ofReal]
      push_cast; ring
    have huv : ‖herm u v‖ ≤ Real.sin θ₁ * Real.sin θ₂ := by
      calc ‖herm u v‖ ≤ hermNorm u * hermNorm v := norm_herm_le u v
        _ = Real.sin θ₁ * Real.sin θ₂ := by rw [hu_norm, hv_norm]
    have hcos_le : Real.cos (θ₁ + θ₂) ≤ ‖herm a2 c2‖ := by
      rw [Real.cos_add, hac]
      have htri := norm_sub_norm_le (((Real.cos θ₁ * Real.cos θ₂ : ℝ) : ℂ)) (-herm u v)
      rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg] at htri
      · linarith
      · exact mul_nonneg
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [fsDist_nonneg a2 b1, Real.pi_pos], fsDist_le_pi_div_two _ _⟩)
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [fsDist_nonneg b1 c2, Real.pi_pos], fsDist_le_pi_div_two _ _⟩)
    unfold fsDist
    rw [hna2, hnc2, mul_one, div_one]
    calc Real.arccos ‖herm a2 c2‖
        ≤ Real.arccos (Real.cos (θ₁ + θ₂)) := Real.arccos_le_arccos hcos_le
      _ = θ₁ + θ₂ := Real.arccos_cos (add_nonneg (fsDist_nonneg _ _) (fsDist_nonneg _ _))
          (by linarith [Real.pi_pos])

/-! ### Affine chart Fubini–Study lower bound -/

def lift3 (z : Fin 3 → ℂ) : Fin 4 → ℂ := fun i =>
  if h : i.val < 3 then z ⟨i.val, h⟩ else 1

@[simp] lemma lift3_zero (z : Fin 3 → ℂ) : lift3 z 0 = z 0 := rfl
@[simp] lemma lift3_one (z : Fin 3 → ℂ) : lift3 z 1 = z 1 := rfl
@[simp] lemma lift3_two (z : Fin 3 → ℂ) : lift3 z 2 = z 2 := rfl
@[simp] lemma lift3_three (z : Fin 3 → ℂ) : lift3 z 3 = 1 := rfl

lemma lift3_ne_zero (z : Fin 3 → ℂ) : lift3 z ≠ 0 := by
  intro h
  have h3 := congr_fun h 3
  simp at h3

lemma hermNorm_lift3_sq (z : Fin 3 → ℂ) : hermNorm (lift3 z) ^ 2 = hermNorm z ^ 2 + 1 := by
  rw [hermNorm_sq, hermNorm_sq, Fin.sum_univ_four, Fin.sum_univ_three]
  simp

lemma hermNorm_lift3_le (z : Fin 3 → ℂ) (hz : hermNorm z ≤ 1) :
    hermNorm (lift3 z) ≤ Real.sqrt 2 := by
  have hsq : hermNorm (lift3 z) ^ 2 ≤ 2 := by
    rw [hermNorm_lift3_sq]
    nlinarith [hermNorm_nonneg z]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hermNorm_nonneg (lift3 z), Real.sqrt_nonneg 2]

lemma fsDist_lift3_ge {z w : Fin 3 → ℂ} (hz : hermNorm z ≤ 1) (hw : hermNorm w ≤ 1) :
    hermNorm (z - w) / 2 ≤ fsDist (lift3 z) (lift3 w) := by
  have hlag := lagrange_identity (lift3 z) (lift3 w)
  have h1 : 2 * hermNorm (z - w) ^ 2 ≤
      ∑ i : Fin 4, ∑ j : Fin 4, ‖lift3 z i * lift3 w j - lift3 z j * lift3 w i‖ ^ 2 := by
    rw [hermNorm_sq, Fin.sum_univ_three, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, lift3_zero, lift3_one, lift3_two, lift3_three,
      mul_one, one_mul, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, zero_add, Pi.sub_apply]
    have hsym : ∀ a b : ℂ, ‖b - a‖ ^ 2 = ‖a - b‖ ^ 2 := fun a b => by rw [norm_sub_rev]
    rw [hsym (w 0) (z 0), hsym (w 1) (z 1), hsym (w 2) (z 2)]
    have hnn01 : 0 ≤ ‖z 0 * w 1 - z 1 * w 0‖ ^ 2 := sq_nonneg _
    have hnn02 : 0 ≤ ‖z 0 * w 2 - z 2 * w 0‖ ^ 2 := sq_nonneg _
    have hnn10 : 0 ≤ ‖z 1 * w 0 - z 0 * w 1‖ ^ 2 := sq_nonneg _
    have hnn12 : 0 ≤ ‖z 1 * w 2 - z 2 * w 1‖ ^ 2 := sq_nonneg _
    have hnn20 : 0 ≤ ‖z 2 * w 0 - z 0 * w 2‖ ^ 2 := sq_nonneg _
    have hnn21 : 0 ≤ ‖z 2 * w 1 - z 1 * w 2‖ ^ 2 := sq_nonneg _
    linarith
  have hdiff : hermNorm (z - w) ^ 2 ≤
      (hermNorm (lift3 z) * hermNorm (lift3 w)) ^ 2 - ‖herm (lift3 z) (lift3 w)‖ ^ 2 := by
    linarith
  have hden_pos : 0 < hermNorm (lift3 z) * hermNorm (lift3 w) :=
    mul_pos (hermNorm_pos_of_ne_zero (lift3_ne_zero z)) (hermNorm_pos_of_ne_zero (lift3_ne_zero w))
  have hden_le : hermNorm (lift3 z) * hermNorm (lift3 w) ≤ 2 := by
    calc hermNorm (lift3 z) * hermNorm (lift3 w)
        ≤ Real.sqrt 2 * Real.sqrt 2 :=
          mul_le_mul (hermNorm_lift3_le z hz) (hermNorm_lift3_le w hw)
            (hermNorm_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 := Real.mul_self_sqrt (by norm_num)
  have hsin_sq : (hermNorm (z - w) / 2) ^ 2 ≤ Real.sin (fsDist (lift3 z) (lift3 w)) ^ 2 := by
    rw [sin_fsDist, Real.sq_sqrt]
    · have hden_sq_ne : (hermNorm (lift3 z) * hermNorm (lift3 w)) ^ 2 ≠ 0 := by positivity
      calc (hermNorm (z - w) / 2) ^ 2
          = hermNorm (z - w) ^ 2 / 4 := by ring
        _ ≤ hermNorm (z - w) ^ 2 / (hermNorm (lift3 z) * hermNorm (lift3 w)) ^ 2 := by
            apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            nlinarith
        _ ≤ ((hermNorm (lift3 z) * hermNorm (lift3 w)) ^ 2 - ‖herm (lift3 z) (lift3 w)‖ ^ 2) /
              (hermNorm (lift3 z) * hermNorm (lift3 w)) ^ 2 :=
            div_le_div_of_nonneg_right hdiff (by positivity)
        _ = 1 - (‖herm (lift3 z) (lift3 w)‖ / (hermNorm (lift3 z) * hermNorm (lift3 w))) ^ 2 := by
            rw [sub_div, div_self hden_sq_ne, div_pow]
    · have := fsDist_arg_le_one (lift3 z) (lift3 w)
      have h0 : 0 ≤ ‖herm (lift3 z) (lift3 w)‖ / (hermNorm (lift3 z) * hermNorm (lift3 w)) := by
        positivity
      nlinarith
  have hsin_nn : 0 ≤ Real.sin (fsDist (lift3 z) (lift3 w)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (fsDist_nonneg _ _)
      (le_trans (fsDist_le_pi_div_two _ _) (by linarith [Real.pi_pos]))
  have hsin_ge : hermNorm (z - w) / 2 ≤ Real.sin (fsDist (lift3 z) (lift3 w)) := by
    nlinarith [hermNorm_nonneg (z - w)]
  exact le_trans hsin_ge (Real.sin_le (fsDist_nonneg _ _))

/-! ### Path length properties (subadditivity & symmetry) -/

lemma pathLength_trans_le {x y z : ι → ℂ} (γ₁ : Path x y) (γ₂ : Path y z)
    (hγ₁ : ∀ t, γ₁ t ≠ 0) (hγ₂ : ∀ t, γ₂ t ≠ 0) :
    pathLength (γ₁.trans γ₂) ≤ pathLength γ₁ + pathLength γ₂ := by
  unfold pathLength
  refine iSup_le fun m => iSup_le fun u => iSup_le fun hu => ?_
  let u₁ : ℕ → unitInterval := fun i =>
    ⟨min (2 * (u i : ℝ)) 1,
      ⟨le_min (by linarith [(u i).2.1]) zero_le_one, min_le_right _ _⟩⟩
  let u₂ : ℕ → unitInterval := fun i =>
    ⟨max (2 * (u i : ℝ) - 1) 0,
      ⟨le_max_right _ _, max_le (by linarith [(u i).2.2]) zero_le_one⟩⟩
  have hu₁ : Monotone u₁ := fun i j hij => by
    change min (2 * (u i : ℝ)) 1 ≤ min (2 * (u j : ℝ)) 1
    have hle : (u i : ℝ) ≤ (u j : ℝ) := hu hij
    exact min_le_min_right 1 (by linarith)
  have hu₂ : Monotone u₂ := fun i j hij => by
    change max (2 * (u i : ℝ) - 1) 0 ≤ max (2 * (u j : ℝ) - 1) 0
    have hle : (u i : ℝ) ≤ (u j : ℝ) := hu hij
    exact max_le_max_right 0 (by linarith)
  have hstep : ∀ i : ℕ,
      ENNReal.ofReal (fsDist ((γ₁.trans γ₂) (u (i + 1))) ((γ₁.trans γ₂) (u i))) ≤
        ENNReal.ofReal (fsDist (γ₁ (u₁ (i + 1))) (γ₁ (u₁ i))) +
        ENNReal.ofReal (fsDist (γ₂ (u₂ (i + 1))) (γ₂ (u₂ i))) := by
    intro i
    rw [← ENNReal.ofReal_add (fsDist_nonneg _ _) (fsDist_nonneg _ _)]
    apply ENNReal.ofReal_le_ofReal
    have hle : (u i : ℝ) ≤ (u (i + 1) : ℝ) := hu (Nat.le_succ i)
    by_cases h1 : (u (i + 1) : ℝ) ≤ 1 / 2
    · have h0 : (u i : ℝ) ≤ 1 / 2 := le_trans hle h1
      have ha : (γ₁.trans γ₂) (u (i + 1)) = γ₁ (u₁ (i + 1)) := by
        rw [Path.trans_apply, dif_pos h1]
        congr 1; apply Subtype.ext; change 2 * (u (i + 1) : ℝ) = min (2 * (u (i + 1) : ℝ)) 1
        exact (min_eq_left (by linarith)).symm
      have hb : (γ₁.trans γ₂) (u i) = γ₁ (u₁ i) := by
        rw [Path.trans_apply, dif_pos h0]
        congr 1; apply Subtype.ext; change 2 * (u i : ℝ) = min (2 * (u i : ℝ)) 1
        exact (min_eq_left (by linarith)).symm
      rw [ha, hb]
      linarith [fsDist_nonneg (γ₂ (u₂ (i + 1))) (γ₂ (u₂ i))]
    · push Not at h1
      by_cases h0 : (u i : ℝ) ≤ 1 / 2
      · have ha : (γ₁.trans γ₂) (u (i + 1)) = γ₂ (u₂ (i + 1)) := by
          rw [Path.trans_apply, dif_neg (not_le.mpr h1)]
          congr 1; apply Subtype.ext
          change 2 * (u (i + 1) : ℝ) - 1 = max (2 * (u (i + 1) : ℝ) - 1) 0
          exact (max_eq_left (by linarith)).symm
        have hb : (γ₁.trans γ₂) (u i) = γ₁ (u₁ i) := by
          rw [Path.trans_apply, dif_pos h0]
          congr 1; apply Subtype.ext; change 2 * (u i : ℝ) = min (2 * (u i : ℝ)) 1
          exact (min_eq_left (by linarith)).symm
        have hu1_eq : u₁ (i + 1) = 1 := by
          apply Subtype.ext; exact min_eq_right (by linarith)
        have hu2_eq : u₂ i = 0 := by
          apply Subtype.ext; exact max_eq_right (by linarith)
        rw [ha, hb, hu1_eq, hu2_eq, γ₁.target, γ₂.source]
        calc fsDist (γ₂ (u₂ (i + 1))) (γ₁ (u₁ i))
            ≤ fsDist (γ₂ (u₂ (i + 1))) y + fsDist y (γ₁ (u₁ i)) :=
              fsDist_triangle (hγ₂ _) (by rw [← γ₁.target]; exact hγ₁ 1) (hγ₁ _)
          _ = fsDist y (γ₁ (u₁ i)) + fsDist (γ₂ (u₂ (i + 1))) y := add_comm _ _
      · push Not at h0
        have ha : (γ₁.trans γ₂) (u (i + 1)) = γ₂ (u₂ (i + 1)) := by
          rw [Path.trans_apply, dif_neg (not_le.mpr h1)]
          congr 1; apply Subtype.ext
          change 2 * (u (i + 1) : ℝ) - 1 = max (2 * (u (i + 1) : ℝ) - 1) 0
          exact (max_eq_left (by linarith)).symm
        have hb : (γ₁.trans γ₂) (u i) = γ₂ (u₂ i) := by
          rw [Path.trans_apply, dif_neg (not_le.mpr h0)]
          congr 1; apply Subtype.ext
          change 2 * (u i : ℝ) - 1 = max (2 * (u i : ℝ) - 1) 0
          exact (max_eq_left (by linarith)).symm
        rw [ha, hb]
        linarith [fsDist_nonneg (γ₁ (u₁ (i + 1))) (γ₁ (u₁ i))]
  calc ∑ i ∈ Finset.range m, ENNReal.ofReal (fsDist ((γ₁.trans γ₂) (u (i + 1))) ((γ₁.trans γ₂) (u i)))
      ≤ ∑ i ∈ Finset.range m, (ENNReal.ofReal (fsDist (γ₁ (u₁ (i + 1))) (γ₁ (u₁ i))) +
          ENNReal.ofReal (fsDist (γ₂ (u₂ (i + 1))) (γ₂ (u₂ i)))) :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = (∑ i ∈ Finset.range m, ENNReal.ofReal (fsDist (γ₁ (u₁ (i + 1))) (γ₁ (u₁ i)))) +
        (∑ i ∈ Finset.range m, ENNReal.ofReal (fsDist (γ₂ (u₂ (i + 1))) (γ₂ (u₂ i)))) :=
        Finset.sum_add_distrib
    _ ≤ (⨆ m, ⨆ u, ⨆ (_ : Monotone u), ∑ i ∈ Finset.range m, ENNReal.ofReal (fsDist (γ₁ (u (i + 1))) (γ₁ (u i)))) +
        (⨆ m, ⨆ u, ⨆ (_ : Monotone u), ∑ i ∈ Finset.range m, ENNReal.ofReal (fsDist (γ₂ (u (i + 1))) (γ₂ (u i)))) :=
        add_le_add
          (le_iSup_of_le m (le_iSup_of_le u₁ (le_iSup_of_le hu₁ le_rfl)))
          (le_iSup_of_le m (le_iSup_of_le u₂ (le_iSup_of_le hu₂ le_rfl)))

lemma pathLength_symm_le {x y : ι → ℂ} (γ : Path x y) :
    pathLength γ.symm ≤ pathLength γ := by
  unfold pathLength
  refine iSup_le fun m => iSup_le fun u => iSup_le fun hu => ?_
  let v : ℕ → unitInterval := fun i =>
    if i ≤ m then unitInterval.symm (u (m - i)) else unitInterval.symm (u 0)
  have hv : Monotone v := by
    intro i j hij
    dsimp [v]
    split_ifs with hi hj hj
    · change 1 - (u (m - i) : ℝ) ≤ 1 - (u (m - j) : ℝ)
      have hle : (u (m - j) : ℝ) ≤ (u (m - i) : ℝ) := hu (Nat.sub_le_sub_left hij m)
      linarith
    · change 1 - (u (m - i) : ℝ) ≤ 1 - (u 0 : ℝ)
      have hle : (u 0 : ℝ) ≤ (u (m - i) : ℝ) := hu (Nat.zero_le _)
      linarith
    · omega
    · exact le_rfl
  have hsum : (∑ i ∈ Finset.range m, ENNReal.ofReal (fsDist (γ.symm (u (i + 1))) (γ.symm (u i)))) =
      ∑ i ∈ Finset.range m, ENNReal.ofReal (fsDist (γ (v (i + 1))) (γ (v i))) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 : i + 1 ≤ m := hi
    have h2 : i ≤ m := Nat.le_of_lt hi
    have h3 : m - 1 - i = m - (i + 1) := by omega
    have h4 : m - (i + 1) + 1 = m - i := by omega
    change ENNReal.ofReal (fsDist (γ (unitInterval.symm (u (m - 1 - i + 1))))
        (γ (unitInterval.symm (u (m - 1 - i))))) =
      ENNReal.ofReal (fsDist (γ (v (i + 1))) (γ (v i)))
    simp only [v, h1, h2, ↓reduceIte, h3, h4, fsDist_comm]
  rw [hsum]
  exact le_iSup_of_le m (le_iSup_of_le v (le_iSup_of_le hv le_rfl))

lemma innerDist_le_of_path {S : Set (ι → ℂ)} {x y : ι → ℂ} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ S) : innerDist S x y ≤ pathLength γ :=
  iInf_le_of_le γ (iInf_le_of_le hγ le_rfl)

lemma innerDist_symm {S : Set (ι → ℂ)} {x y : ι → ℂ} :
    innerDist S x y = innerDist S y x := by
  have hle : ∀ a b : ι → ℂ, innerDist S a b ≤ innerDist S b a := fun a b => by
    unfold innerDist
    refine le_iInf fun γ => le_iInf fun hγ => ?_
    exact iInf_le_of_le γ.symm (iInf_le_of_le (fun t => hγ _) (pathLength_symm_le γ))
  exact le_antisymm (hle x y) (hle y x)

lemma innerDist_trans_le {S : Set (ι → ℂ)} (hS0 : ∀ p ∈ S, p ≠ 0) {x y z : ι → ℂ} :
    innerDist S x z ≤ innerDist S x y + innerDist S y z := by
  have h1 : innerDist S x z ≤ ⨅ (γ₁ : Path x y) (_ : ∀ t, γ₁ t ∈ S),
      (pathLength γ₁ + innerDist S y z) := by
    refine le_iInf fun γ₁ => le_iInf fun hγ₁ => ?_
    unfold innerDist
    rw [ENNReal.add_iInf]
    refine le_iInf fun γ₂ => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun hγ₂ => ?_
    refine iInf_le_of_le (γ₁.trans γ₂) (iInf_le_of_le ?_ ?_)
    · intro t
      rw [Path.trans_apply]
      split_ifs <;> [exact hγ₁ _; exact hγ₂ _]
    · exact pathLength_trans_le γ₁ γ₂ (fun t => hS0 _ (hγ₁ t)) (fun t => hS0 _ (hγ₂ t))
  calc innerDist S x z
      ≤ ⨅ (γ₁ : Path x y) (_ : ∀ t, γ₁ t ∈ S), (pathLength γ₁ + innerDist S y z) := h1
    _ = (⨅ (γ₁ : Path x y) (_ : ∀ t, γ₁ t ∈ S), pathLength γ₁) + innerDist S y z := by
        simp only [ENNReal.iInf_add]
    _ = innerDist S x y + innerDist S y z := rfl

end BasicHerm

/-! ### Module 2: Concurrent lines hyperplane section has `minSectionDiam ≤ π` -/

section MinSectionDiam

lemma exists_path_nonzero_complex {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ γ : Path a b, ∀ t, γ t ≠ 0 := by
  let f : unitInterval → ℂ := fun t =>
    (((1 - (t : ℝ)) * ‖a‖ + (t : ℝ) * ‖b‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((1 - (t : ℝ)) * Complex.arg a + (t : ℝ) * Complex.arg b : ℝ) : ℂ))
  have hf_cont : Continuous f := by
    dsimp [f]
    fun_prop
  have hf0 : f 0 = a := by
    dsimp [f]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  have hf1 : f 1 = b := by
    dsimp [f]
    simp only [sub_self, zero_mul, one_mul, zero_add]
    rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨⟨⟨f, hf_cont⟩, hf0, hf1⟩, fun t => ?_⟩
  dsimp [f]
  apply mul_ne_zero
  · have hpos : 0 < (1 - (t : ℝ)) * ‖a‖ + (t : ℝ) * ‖b‖ := by
      have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      by_cases ht : (t : ℝ) = 0
      · rw [ht]; linarith
      · have : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
        nlinarith
    exact_mod_cast hpos.ne'
  · exact Complex.exp_ne_zero _

lemma innerDist_smul_eq_zero {S : Set (Fin 4 → ℂ)}
    (hcone : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ S, c • z ∈ S)
    {x : Fin 4 → ℂ} (hx : x ∈ S) (hx0 : x ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    innerDist S x (c • x) = 0 := by
  obtain ⟨α, hα⟩ := exists_path_nonzero_complex one_ne_zero hc
  let γ : Path x (c • x) :=
    { toFun := fun t => α t • x
      continuous_toFun := α.continuous.smul continuous_const
      source' := by simp [α.source]
      target' := by simp [α.target] }
  have hγS : ∀ t, γ t ∈ S := fun t => hcone (α t) (hα t) x hx
  have hlen : pathLength γ ≤ 0 := by
    unfold pathLength
    refine iSup_le fun m => iSup_le fun u => iSup_le fun _ => ?_
    have h0 : (∑ i ∈ Finset.range m, ENNReal.ofReal (fsDist (γ (u (i + 1))) (γ (u i)))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      change ENNReal.ofReal (fsDist (α (u (i + 1)) • x) (α (u i) • x)) = 0
      rw [fsDist_smul_left (hα _), fsDist_smul_right (hα _), fsDist_self hx0, ENNReal.ofReal_zero]
    rw [h0]
  exact le_antisymm (le_trans (innerDist_le_of_path γ hγS) hlen) bot_le

lemma minSectionDiam_le_pi (F : MvPolynomial (Fin 4) ℂ) (d : ℕ) (hd : 1 ≤ d)
    (ε : ℂ) (hε : ε ≠ 0)
    (hF3 : ∀ z : Fin 4 → ℂ, z 3 = 0 → MvPolynomial.eval z F = ε * (z 0 ^ d + z 1 ^ d)) :
    minSectionDiam F ≤ ENNReal.ofReal Real.pi := by
  let v : Fin 4 → ℂ := fun i => if i = 3 then 1 else 0
  have hv : v ≠ 0 := by
    intro h; have := congr_fun h 3; simp [v] at this
  refine le_trans (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
  set S := hyperplaneSection F v
  have hS_iff : ∀ z : Fin 4 → ℂ, z ∈ S ↔ z ≠ 0 ∧ z 3 = 0 ∧ z 0 ^ d + z 1 ^ d = 0 := by
    intro z
    have hsum_v : (∑ i : Fin 4, v i * z i) = z 3 := by
      rw [Fin.sum_univ_four]; simp [v]
    change z ≠ 0 ∧ MvPolynomial.eval z F = 0 ∧ (∑ i : Fin 4, v i * z i) = 0 ↔ _
    rw [hsum_v]
    constructor
    · rintro ⟨hz0, hFz, hz3⟩
      rw [hF3 z hz3, mul_eq_zero] at hFz
      exact ⟨hz0, hz3, hFz.resolve_left hε⟩
    · rintro ⟨hz0, hz3, hsum⟩
      exact ⟨hz0, by rw [hF3 z hz3, hsum, mul_zero], hz3⟩
  have hS0 : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS_iff p).mp hp |>.1
  have hcone : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ S, c • z ∈ S := by
    intro c hc z hz
    rw [hS_iff] at hz ⊢
    refine ⟨smul_ne_zero hc hz.1, by simp [hz.2.1], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add, hz.2.2, mul_zero]
  let p₀ : Fin 4 → ℂ := fun i => if i = 2 then 1 else 0
  have hp₀ : p₀ ∈ S := by
    rw [hS_iff]
    refine ⟨by intro h; have := congr_fun h 2; simp [p₀] at this, by simp [p₀], ?_⟩
    simp [p₀, zero_pow (by omega : d ≠ 0)]
  have h_to_p0 : ∀ x ∈ S, innerDist S x p₀ ≤ ENNReal.ofReal (Real.pi / 2) := by
    intro x hx
    have hx' := (hS_iff x).mp hx
    by_cases h01 : x 0 = 0 ∧ x 1 = 0
    · have hx2 : x 2 ≠ 0 := by
        intro h2
        apply hx'.1
        ext i; fin_cases i <;> simp [h01.1, h01.2, h2, hx'.2.1]
      have hx_eq : x = x 2 • p₀ := by
        ext i; fin_cases i <;> simp [p₀, h01.1, h01.2, hx'.2.1]
      rw [hx_eq, innerDist_symm, innerDist_smul_eq_zero hcone hp₀ (hS0 _ hp₀) hx2]
      exact bot_le
    · let phase : ℂ := if x 2 = 0 then 1 else (‖x 2‖ : ℂ) / x 2
      have hphase_norm : ‖phase‖ = 1 := by
        dsimp [phase]; split_ifs with h
        · simp
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr h)]
      let c : ℂ := phase * ((hermNorm x : ℂ)⁻¹)
      have hc : c ≠ 0 := by
        apply mul_ne_zero
        · intro h; rw [h, norm_zero] at hphase_norm; norm_num at hphase_norm
        · exact inv_ne_zero (by exact_mod_cast (hermNorm_pos_of_ne_zero hx'.1).ne')
      let x1 : Fin 4 → ℂ := c • x
      have hx1 : x1 ∈ S := hcone c hc x hx
      have hx1' := (hS_iff x1).mp hx1
      have hnx1 : hermNorm x1 = 1 := by
        rw [hermNorm_smul, norm_mul, hphase_norm, one_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (hermNorm_nonneg x), inv_mul_cancel₀ (hermNorm_pos_of_ne_zero hx'.1).ne']
      have hx12_eq : x1 2 = ((‖x 2‖ / hermNorm x : ℝ) : ℂ) := by
        change c * x 2 = _
        dsimp [c, phase]
        split_ifs with h
        · simp [h]
        · push_cast
          field_simp [h]
      set r : ℝ := ‖x 2‖ / hermNorm x
      have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) (hermNorm_nonneg _)
      have hs_sq : ‖x1 0‖ ^ 2 + ‖x1 1‖ ^ 2 = 1 - r ^ 2 := by
        have h1 : hermNorm x1 ^ 2 = 1 := by rw [hnx1]; norm_num
        rw [hermNorm_sq, Fin.sum_univ_four, hx1'.2.1, hx12_eq, Complex.norm_real,
          Real.norm_of_nonneg hr0] at h1
        simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h1
        linarith
      have hs_pos : 0 < ‖x1 0‖ ^ 2 + ‖x1 1‖ ^ 2 := by
        have hnot : ¬ (x1 0 = 0 ∧ x1 1 = 0) := by
          rintro ⟨h0, h1⟩
          apply h01
          exact ⟨(mul_eq_zero.mp h0).resolve_left hc, (mul_eq_zero.mp h1).resolve_left hc⟩
        by_cases h0 : x1 0 = 0
        · have h1 : x1 1 ≠ 0 := fun h1 => hnot ⟨h0, h1⟩
          positivity
        · positivity
      have hr_lt : r < 1 := by nlinarith
      set φ : ℝ := Real.arccos r
      have hφ0 : 0 < φ := by
        rw [← Real.arccos_one]
        exact Real.arccos_lt_arccos (by linarith) hr_lt le_rfl
      have hφ_le : φ ≤ Real.pi / 2 := by
        rw [← Real.arccos_zero]
        exact Real.arccos_le_arccos hr0
      have hcosφ : Real.cos φ = r := Real.cos_arccos (by linarith) (le_of_lt hr_lt)
      have hsinφ_sq : Real.sin φ ^ 2 = ‖x1 0‖ ^ 2 + ‖x1 1‖ ^ 2 := by
        rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith), hs_sq]
      have hsinφ_pos : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi hφ0 (lt_of_le_of_lt hφ_le (by linarith [Real.pi_pos]))
      let scale : unitInterval → ℝ := fun t => Real.sin ((1 - (t : ℝ)) * φ) / Real.sin φ
      let γfun : unitInterval → Fin 4 → ℂ := fun t i =>
        if i = 0 then ((scale t : ℝ) : ℂ) * x1 0
        else if i = 1 then ((scale t : ℝ) : ℂ) * x1 1
        else if i = 2 then ((Real.cos ((1 - (t : ℝ)) * φ) : ℝ) : ℂ)
        else 0
      have hγ_cont : Continuous γfun := by
        apply continuous_pi
        intro i; fin_cases i <;> dsimp [γfun, scale] <;> fun_prop
      have hγ0 : γfun 0 = x1 := by
        ext i; fin_cases i
        · change ((Real.sin ((1 - (0 : ℝ)) * φ) / Real.sin φ : ℝ) : ℂ) * x1 0 = x1 0
          rw [sub_zero, one_mul, div_self hsinφ_pos.ne', Complex.ofReal_one, one_mul]
        · change ((Real.sin ((1 - (0 : ℝ)) * φ) / Real.sin φ : ℝ) : ℂ) * x1 1 = x1 1
          rw [sub_zero, one_mul, div_self hsinφ_pos.ne', Complex.ofReal_one, one_mul]
        · change ((Real.cos ((1 - (0 : ℝ)) * φ) : ℝ) : ℂ) = x1 2
          rw [sub_zero, one_mul, hcosφ, hx12_eq]
        · exact hx1'.2.1.symm
      have hγ1 : γfun 1 = p₀ := by
        ext i; fin_cases i <;> simp [γfun, scale, p₀]
      let γ : Path x1 p₀ := ⟨⟨γfun, hγ_cont⟩, hγ0, hγ1⟩
      have hγ_norm : ∀ t, hermNorm (γ t) = 1 := by
        intro t
        have hsq : hermNorm (γ t) ^ 2 = 1 := by
          rw [hermNorm_sq, Fin.sum_univ_four]
          change ‖((scale t : ℝ) : ℂ) * x1 0‖ ^ 2 + ‖((scale t : ℝ) : ℂ) * x1 1‖ ^ 2 +
            ‖((Real.cos ((1 - (t : ℝ)) * φ) : ℝ) : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, norm_zero,
            zero_pow (by norm_num : 2 ≠ 0), add_zero]
          rw [← mul_add, ← hsinφ_sq]
          dsimp [scale]
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hsinφ_pos.ne')]
          exact Real.sin_sq_add_cos_sq _
        nlinarith [hermNorm_nonneg (γ t)]
      have hγS : ∀ t, γ t ∈ S := by
        intro t
        rw [hS_iff]
        refine ⟨fun h => by
            have hnt := hγ_norm t
            rw [h, (hermNorm_eq_zero_iff 0).mpr rfl] at hnt
            norm_num at hnt,
          by simp [γ, γfun], ?_⟩
        change (((scale t : ℝ) : ℂ) * x1 0) ^ d + (((scale t : ℝ) : ℂ) * x1 1) ^ d = 0
        rw [mul_pow, mul_pow, ← mul_add, hx1'.2.2, mul_zero]
      have hγ_dist : ∀ s t : unitInterval, fsDist (γ t) (γ s) = |(t : ℝ) - (s : ℝ)| * φ := by
        intro s t
        have hherm : herm (γ t) (γ s) = ((Real.cos (((t : ℝ) - (s : ℝ)) * φ) : ℝ) : ℂ) := by
          rw [herm, Fin.sum_univ_four]
          change star (((scale t : ℝ) : ℂ) * x1 0) * (((scale s : ℝ) : ℂ) * x1 0) +
            star (((scale t : ℝ) : ℂ) * x1 1) * (((scale s : ℝ) : ℂ) * x1 1) +
            star ((Real.cos ((1 - (t : ℝ)) * φ) : ℝ) : ℂ) * ((Real.cos ((1 - (s : ℝ)) * φ) : ℝ) : ℂ) +
            star (0 : ℂ) * (0 : ℂ) = _
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal, map_zero, zero_mul, add_zero]
          have hc0 : starRingEnd ℂ (x1 0) * x1 0 = ((‖x1 0‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul']; push_cast; rfl
          have hc1 : starRingEnd ℂ (x1 1) * x1 1 = ((‖x1 1‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul']; push_cast; rfl
          have hre : (scale t : ℂ) * starRingEnd ℂ (x1 0) * ((scale s : ℂ) * x1 0) +
              (scale t : ℂ) * starRingEnd ℂ (x1 1) * ((scale s : ℂ) * x1 1) =
              ((scale t * scale s * (‖x1 0‖ ^ 2 + ‖x1 1‖ ^ 2) : ℝ) : ℂ) := by
            calc (scale t : ℂ) * starRingEnd ℂ (x1 0) * ((scale s : ℂ) * x1 0) +
                  (scale t : ℂ) * starRingEnd ℂ (x1 1) * ((scale s : ℂ) * x1 1)
                = (scale t : ℂ) * (scale s : ℂ) *
                    (starRingEnd ℂ (x1 0) * x1 0 + starRingEnd ℂ (x1 1) * x1 1) := by ring
              _ = (scale t : ℂ) * (scale s : ℂ) * (((‖x1 0‖ ^ 2 : ℝ) : ℂ) + ((‖x1 1‖ ^ 2 : ℝ) : ℂ)) := by
                    rw [hc0, hc1]
              _ = _ := by push_cast; ring
          rw [hre]
          norm_cast
          rw [← hsinφ_sq]
          dsimp [scale]
          have hdiv : Real.sin ((1 - (t : ℝ)) * φ) / Real.sin φ *
              (Real.sin ((1 - (s : ℝ)) * φ) / Real.sin φ) * Real.sin φ ^ 2 =
              Real.sin ((1 - (t : ℝ)) * φ) * Real.sin ((1 - (s : ℝ)) * φ) := by
            field_simp [hsinφ_pos.ne']
          rw [hdiv]
          have hsub : ((t : ℝ) - (s : ℝ)) * φ = (1 - (s : ℝ)) * φ - (1 - (t : ℝ)) * φ := by ring
          rw [hsub, Real.cos_sub]
          ring
        unfold fsDist
        rw [hγ_norm, hγ_norm, mul_one, div_one, hherm, Complex.norm_real]
        have habs_le : |((t : ℝ) - (s : ℝ)) * φ| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos hφ0]
          have hts : |(t : ℝ) - (s : ℝ)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2, s.2.1, s.2.2]
          nlinarith
        have hcos_nn : 0 ≤ Real.cos (((t : ℝ) - (s : ℝ)) * φ) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.mp habs_le], (abs_le.mp habs_le).2⟩
        rw [Real.norm_of_nonneg hcos_nn, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _)
          (le_trans habs_le (by linarith [Real.pi_pos])), abs_mul, abs_of_pos hφ0]
      have hlen : pathLength γ ≤ ENNReal.ofReal (Real.pi / 2) := by
        unfold pathLength
        refine iSup_le fun m => iSup_le fun u => iSup_le fun hu => ?_
        have hsum_eq : (∑ i ∈ Finset.range m, ENNReal.ofReal (fsDist (γ (u (i + 1))) (γ (u i)))) =
            ENNReal.ofReal (((u m : ℝ) - (u 0 : ℝ)) * φ) := by
          have h1 : ∀ i, fsDist (γ (u (i + 1))) (γ (u i)) =
              ((u (i + 1) : ℝ) - (u i : ℝ)) * φ := fun i => by
            have hle : (u i : ℝ) ≤ (u (i + 1) : ℝ) := hu (Nat.le_succ i)
            rw [hγ_dist, abs_of_nonneg (sub_nonneg.mpr hle)]
          simp_rw [h1]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
            have hle : (u i : ℝ) ≤ (u (i + 1) : ℝ) := hu (Nat.le_succ i)
            exact mul_nonneg (sub_nonneg.mpr hle) (le_of_lt hφ0))]
          congr 1
          rw [← Finset.sum_mul, Finset.sum_range_sub (fun i => (u i : ℝ))]
        rw [hsum_eq]
        apply ENNReal.ofReal_le_ofReal
        have hdiff : (u m : ℝ) - (u 0 : ℝ) ≤ 1 := by linarith [(u m).2.2, (u 0).2.1]
        nlinarith
      calc innerDist S x p₀
          ≤ innerDist S x x1 + innerDist S x1 p₀ := innerDist_trans_le hS0
        _ = 0 + innerDist S x1 p₀ := by rw [innerDist_smul_eq_zero hcone hx hx'.1 hc]
        _ = innerDist S x1 p₀ := zero_add _
        _ ≤ pathLength γ := innerDist_le_of_path γ hγS
        _ ≤ ENNReal.ofReal (Real.pi / 2) := hlen
  unfold innerDiam
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  calc innerDist S x y
      ≤ innerDist S x p₀ + innerDist S p₀ y := innerDist_trans_le hS0
    _ = innerDist S x p₀ + innerDist S y p₀ := by rw [innerDist_symm (x := p₀) (y := y)]
    _ ≤ ENNReal.ofReal (Real.pi / 2) + ENNReal.ofReal (Real.pi / 2) :=
        add_le_add (h_to_p0 x hx) (h_to_p0 y hy)
    _ = ENNReal.ofReal Real.pi := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end MinSectionDiam

/-! ### Module 3: Spherical Cap Covering & Labyrinth Path Lower Bound -/

section Labyrinth

open Classical

def toR6 (z : Fin 3 → ℂ) : Fin 6 → ℝ := fun k =>
  match k.val with
  | 0 => (z 0).re
  | 1 => (z 0).im
  | 2 => (z 1).re
  | 3 => (z 1).im
  | 4 => (z 2).re
  | _ => (z 2).im

def ofR6 (v : Fin 6 → ℝ) : Fin 3 → ℂ := fun i =>
  match i.val with
  | 0 => ⟨v 0, v 1⟩
  | 1 => ⟨v 2, v 3⟩
  | _ => ⟨v 4, v 5⟩

lemma ofR6_toR6 (z : Fin 3 → ℂ) : ofR6 (toR6 z) = z := by
  ext i; fin_cases i <;> exact Complex.ext rfl rfl

lemma toR6_ofR6 (v : Fin 6 → ℝ) : toR6 (ofR6 v) = v := by
  ext k; fin_cases k <;> rfl

lemma toR6_sub (z w : Fin 3 → ℂ) (k : Fin 6) : toR6 (z - w) k = toR6 z k - toR6 w k := by
  fin_cases k <;> rfl

lemma hermNorm_sq_eq_sum_toR6 (z : Fin 3 → ℂ) :
    hermNorm z ^ 2 = ∑ k : Fin 6, toR6 z k ^ 2 := by
  rw [hermNorm_sq, Fin.sum_univ_three, Fin.sum_univ_six]
  simp only [toR6, Fin.val_zero, Fin.val_one, Fin.val_two, Complex.sq_norm, Complex.normSq_apply]
  change (z 0).re * (z 0).re + (z 0).im * (z 0).im +
      ((z 1).re * (z 1).re + (z 1).im * (z 1).im) +
      ((z 2).re * (z 2).re + (z 2).im * (z 2).im) =
    (z 0).re ^ 2 + (z 0).im ^ 2 + (z 1).re ^ 2 + (z 1).im ^ 2 + (z 2).re ^ 2 + (z 2).im ^ 2
  ring

lemma abs_toR6_le_hermNorm (z : Fin 3 → ℂ) (k : Fin 6) : |toR6 z k| ≤ hermNorm z := by
  have h1 : toR6 z k ^ 2 ≤ ∑ j : Fin 6, toR6 z j ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin 6 => toR6 z j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  rw [← hermNorm_sq_eq_sum_toR6] at h1
  have h2 : |toR6 z k| ^ 2 ≤ hermNorm z ^ 2 := by rw [sq_abs]; exact h1
  nlinarith [abs_nonneg (toR6 z k), hermNorm_nonneg z]

abbrev Color : Type := Fin 6 → Fin 34

lemma exists_color_equiv : ∃ c : ℕ, 0 < c ∧ Nonempty (Fin c ≃ Color) :=
  ⟨Fintype.card Color, Fintype.card_pos, ⟨(Fintype.equivFin Color).symm⟩⟩

noncomputable def rawGrid (m : ℕ) : Finset (Fin 6 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 6 => Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ))

def gridColor (g : Fin 6 → ℤ) : Color := fun k =>
  ⟨(g k % 34).toNat, by
    have h1 : 0 ≤ g k % 34 := Int.emod_nonneg _ (by norm_num)
    have h2 : g k % 34 < 34 := Int.emod_lt_of_pos _ (by norm_num)
    omega⟩

noncomputable def gridVec (m : ℕ) (g : Fin 6 → ℤ) : Fin 3 → ℂ :=
  ofR6 (fun k => (g k : ℝ) / (m : ℝ))

noncomputable def goodGrid (m : ℕ) (col : Color) : Finset (Fin 6 → ℤ) :=
  (rawGrid m).filter fun g =>
    gridColor g = col ∧
    1 - 2 / (m : ℝ) ≤ hermNorm (gridVec m g) ∧
    hermNorm (gridVec m g) ≤ 1 + 2 / (m : ℝ)

noncomputable def unitGridVec (m : ℕ) (g : Fin 6 → ℤ) : Fin 3 → ℂ :=
  ((hermNorm (gridVec m g) : ℂ)⁻¹) • gridVec m g

noncomputable def centers (m : ℕ) (col : Color) : Finset (Fin 3 → ℂ) :=
  (goodGrid m col).image (unitGridVec m)

lemma hermNorm_unitGridVec {m : ℕ} (hm : 20 ≤ m) {col : Color} {g : Fin 6 → ℤ}
    (hg : g ∈ goodGrid m col) : hermNorm (unitGridVec m g) = 1 := by
  simp only [goodGrid, Finset.mem_filter] at hg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hnorm_pos : 0 < hermNorm (gridVec m g) := by
    have h1 : 2 / (m : ℝ) ≤ 2 / 20 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hm)
    linarith [hg.2.2.1]
  rw [unitGridVec, hermNorm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (hermNorm_nonneg _), inv_mul_cancel₀ hnorm_pos.ne']

lemma centers_unit {m : ℕ} (hm : 20 ≤ m) (col : Color) {u : Fin 3 → ℂ} (hu : u ∈ centers m col) :
    hermNorm u = 1 := by
  simp only [centers, Finset.mem_image] at hu
  obtain ⟨g, hg, rfl⟩ := hu
  exact hermNorm_unitGridVec hm hg

lemma hermNorm_sub_unitGridVec {m : ℕ} (hm : 20 ≤ m) {col : Color} {g : Fin 6 → ℤ}
    (hg : g ∈ goodGrid m col) :
    hermNorm (gridVec m g - unitGridVec m g) ≤ 2 / (m : ℝ) := by
  simp only [goodGrid, Finset.mem_filter] at hg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hnorm_pos : 0 < hermNorm (gridVec m g) := by
    have h1 : 2 / (m : ℝ) ≤ 2 / 20 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hm)
    linarith [hg.2.2.1]
  have hdiff : gridVec m g - unitGridVec m g =
      (((1 - (hermNorm (gridVec m g))⁻¹ : ℝ) : ℂ)) • gridVec m g := by
    dsimp [unitGridVec]
    ext i
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul]
  rw [hdiff, hermNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  have heq : |1 - (hermNorm (gridVec m g))⁻¹| * hermNorm (gridVec m g) =
      |hermNorm (gridVec m g) - 1| := by
    rw [← abs_of_pos hnorm_pos, ← abs_mul, abs_of_pos hnorm_pos]
    congr 1
    field_simp [hnorm_pos.ne']
  rw [heq, abs_le]
  constructor <;> linarith [hg.2.2.1, hg.2.2.2]

lemma centers_separated {m : ℕ} (hm : 20 ≤ m) (col : Color)
    {u u' : Fin 3 → ℂ} (hu : u ∈ centers m col) (hu' : u' ∈ centers m col) (hne : u ≠ u') :
    30 / (m : ℝ) ≤ hermNorm (u - u') := by
  simp only [centers, Finset.mem_image] at hu hu'
  obtain ⟨g, hg, rfl⟩ := hu
  obtain ⟨g', hg', rfl⟩ := hu'
  have hgg' : g ≠ g' := fun h => hne (by rw [h])
  have hg_col : gridColor g = col := (Finset.mem_filter.mp hg).2.1
  have hg'_col : gridColor g' = col := (Finset.mem_filter.mp hg').2.1
  have ⟨k, hk⟩ : ∃ k : Fin 6, g k ≠ g' k := by
    by_contra h; push Not at h; exact hgg' (funext h)
  have hmod : g k % 34 = g' k % 34 := by
    have hcol_k : (gridColor g k).val = (gridColor g' k).val := by rw [hg_col, hg'_col]
    dsimp [gridColor] at hcol_k
    have h1 : 0 ≤ g k % 34 := Int.emod_nonneg _ (by norm_num)
    have h2 : 0 ≤ g' k % 34 := Int.emod_nonneg _ (by norm_num)
    omega
  have hdiff_int : (34 : ℤ) ≤ |g k - g' k| := by
    have hdvd : (34 : ℤ) ∣ (g k - g' k) := ⟨g k / 34 - g' k / 34, by omega⟩
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := fun h0 => hk (by omega)
    rw [hq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 34)]
    have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hgrid_dist : 34 / (m : ℝ) ≤ hermNorm (gridVec m g - gridVec m g') := by
    have hcoord : |toR6 (gridVec m g - gridVec m g') k| ≤ hermNorm (gridVec m g - gridVec m g') :=
      abs_toR6_le_hermNorm _ k
    rw [toR6_sub, gridVec, gridVec, toR6_ofR6, toR6_ofR6, ← sub_div, abs_div,
      abs_of_pos hm_pos] at hcoord
    have hcast : (34 : ℝ) ≤ |(g k : ℝ) - (g' k : ℝ)| := by
      have : ((34 : ℤ) : ℝ) ≤ ((|g k - g' k| : ℤ) : ℝ) := by exact_mod_cast hdiff_int
      simpa using this
    exact le_trans (div_le_div_of_nonneg_right hcast hm_pos.le) hcoord
  have h1 := hermNorm_sub_unitGridVec hm hg
  have h2 := hermNorm_sub_unitGridVec hm hg'
  have htri : hermNorm (gridVec m g - gridVec m g') ≤
      hermNorm (gridVec m g - unitGridVec m g) +
      hermNorm (unitGridVec m g - unitGridVec m g') +
      hermNorm (unitGridVec m g' - gridVec m g') := by
    have ha := hermNorm_sub_triangle (gridVec m g) (unitGridVec m g) (gridVec m g')
    have hb := hermNorm_sub_triangle (unitGridVec m g) (unitGridVec m g') (gridVec m g')
    linarith
  have h2' : hermNorm (unitGridVec m g' - gridVec m g') =
      hermNorm (gridVec m g' - unitGridVec m g') := by
    rw [← neg_sub, hermNorm_neg]
  have h30 : (34 : ℝ) / (m : ℝ) - 2 / (m : ℝ) - 2 / (m : ℝ) = 30 / (m : ℝ) := by ring
  linarith

lemma centers_cover {m : ℕ} (hm : 20 ≤ m) {x : Fin 3 → ℂ} (hx : hermNorm x = 1) :
    ∃ col : Color, ∃ u ∈ centers m col, hermNorm (x - u) ≤ 3 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let g : Fin 6 → ℤ := fun k => round ((m : ℝ) * toR6 x k)
  have hg_raw : g ∈ rawGrid m := by
    simp only [rawGrid, Fintype.mem_piFinset, Finset.mem_Icc]
    intro k
    have hk : |toR6 x k| ≤ 1 := by rw [← hx]; exact abs_toR6_le_hermNorm x k
    have hmul : |(m : ℝ) * toR6 x k| ≤ (m : ℝ) := by
      rw [abs_mul, abs_of_pos hm_pos]
      nlinarith
    have hsub := abs_sub_round ((m : ℝ) * toR6 x k)
    have hgk_real : |(g k : ℝ)| ≤ (m : ℝ) + 1 / 2 := by
      have htri := abs_sub_abs_le_abs_sub (g k : ℝ) ((m : ℝ) * toR6 x k)
      have hrev : |(g k : ℝ) - (m : ℝ) * toR6 x k| = |(m : ℝ) * toR6 x k - (g k : ℝ)| := abs_sub_comm _ _
      linarith
    have hle1 : (g k : ℝ) ≤ ((m + 1 : ℤ) : ℝ) := by
      push_cast; linarith [(abs_le.mp hgk_real).2]
    have hle2 : ((-(m + 1 : ℤ) : ℤ) : ℝ) ≤ (g k : ℝ) := by
      push_cast; linarith [(abs_le.mp hgk_real).1]
    exact ⟨by exact_mod_cast hle2, by exact_mod_cast hle1⟩
  have hdist_gv : hermNorm (x - gridVec m g) ≤ 3 / (2 * (m : ℝ)) := by
    have hsq : hermNorm (x - gridVec m g) ^ 2 ≤ (3 / (2 * (m : ℝ))) ^ 2 := by
      rw [hermNorm_sq_eq_sum_toR6]
      have hterm : ∀ k : Fin 6, toR6 (x - gridVec m g) k ^ 2 ≤ (1 / (2 * (m : ℝ))) ^ 2 := by
        intro k
        rw [toR6_sub, gridVec, toR6_ofR6]
        have habs : |toR6 x k - (g k : ℝ) / (m : ℝ)| ≤ 1 / (2 * (m : ℝ)) := by
          have h1 : toR6 x k - (g k : ℝ) / (m : ℝ) = ((m : ℝ) * toR6 x k - (g k : ℝ)) / (m : ℝ) := by
            field_simp [hm_pos.ne']
          rw [h1, abs_div, abs_of_pos hm_pos]
          have h2 : |(m : ℝ) * toR6 x k - (g k : ℝ)| ≤ 1 / 2 := abs_sub_round _
          calc |(m : ℝ) * toR6 x k - (g k : ℝ)| / (m : ℝ)
              ≤ (1 / 2) / (m : ℝ) := div_le_div_of_nonneg_right h2 hm_pos.le
            _ = 1 / (2 * (m : ℝ)) := by ring
        have hsq1 : |toR6 x k - (g k : ℝ) / (m : ℝ)| ^ 2 ≤ (1 / (2 * (m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [sq_abs] using hsq1
      calc ∑ k : Fin 6, toR6 (x - gridVec m g) k ^ 2
          ≤ ∑ _k : Fin 6, (1 / (2 * (m : ℝ))) ^ 2 := Finset.sum_le_sum fun k _ => hterm k
        _ = 6 * (1 / (2 * (m : ℝ))) ^ 2 := by simp
        _ ≤ (3 / (2 * (m : ℝ))) ^ 2 := by
            have : 0 ≤ (1 / (2 * (m : ℝ))) ^ 2 := sq_nonneg _
            ring_nf
            nlinarith [sq_nonneg ((m : ℝ)⁻¹)]
    nlinarith [hermNorm_nonneg (x - gridVec m g), div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (by positivity : (0 : ℝ) ≤ 2 * m)]
  have hnorm_diff : |hermNorm (gridVec m g) - 1| ≤ 3 / (2 * (m : ℝ)) := by
    have h1 := abs_hermNorm_sub_le (gridVec m g) x
    rw [hx] at h1
    have h2 : hermNorm (gridVec m g - x) = hermNorm (x - gridVec m g) := by
      rw [← neg_sub, hermNorm_neg]
    rw [h2] at h1
    exact le_trans h1 hdist_gv
  have hg_good : g ∈ goodGrid m (gridColor g) := by
    simp only [goodGrid, Finset.mem_filter]
    refine ⟨hg_raw, trivial, ?_, ?_⟩
    · have := (abs_le.mp hnorm_diff).1
      have hle : 3 / (2 * (m : ℝ)) ≤ 2 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
      linarith
    · have := (abs_le.mp hnorm_diff).2
      have hle : 3 / (2 * (m : ℝ)) ≤ 2 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
      linarith
  refine ⟨gridColor g, unitGridVec m g, Finset.mem_image_of_mem _ hg_good, ?_⟩
  have hgu : hermNorm (gridVec m g - unitGridVec m g) ≤ 3 / (2 * (m : ℝ)) := by
    have hnorm_pos : 0 < hermNorm (gridVec m g) := by
      have h1 : 3 / (2 * (m : ℝ)) ≤ 3 / 40 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        have : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      linarith [(abs_le.mp hnorm_diff).1]
    have hdiff : gridVec m g - unitGridVec m g =
        (((1 - (hermNorm (gridVec m g))⁻¹ : ℝ) : ℂ)) • gridVec m g := by
      dsimp [unitGridVec]; ext i; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul]
    rw [hdiff, hermNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    have heq : |1 - (hermNorm (gridVec m g))⁻¹| * hermNorm (gridVec m g) =
        |hermNorm (gridVec m g) - 1| := by
      rw [← abs_of_pos hnorm_pos, ← abs_mul, abs_of_pos hnorm_pos]
      congr 1; field_simp [hnorm_pos.ne']
    rw [heq]; exact hnorm_diff
  calc hermNorm (x - unitGridVec m g)
      ≤ hermNorm (x - gridVec m g) + hermNorm (gridVec m g - unitGridVec m g) :=
        hermNorm_sub_triangle _ _ _
    _ ≤ 3 / (2 * (m : ℝ)) + 3 / (2 * (m : ℝ)) := add_le_add hdist_gv hgu
    _ = 3 / (m : ℝ) := by ring

/-- Spherical cap of center `R • u` and Euclidean radius `R * ρ` on the sphere of radius `R`. -/
def Cap (u : Fin 3 → ℂ) (R ρ : ℝ) : Set (Fin 3 → ℂ) :=
  {z | hermNorm z = R ∧ hermNorm (z - ((R : ℝ) : ℂ) • u) ≤ R * ρ}

lemma cap_re_ge {u z : Fin 3 → ℂ} {R ρ : ℝ} (hu : hermNorm u = 1) (hR : 0 < R)
    (hz : z ∈ Cap u R ρ) :
    R * ρ ^ 2 / 4 ≤ (herm u z - (((R * (1 - 3 * ρ ^ 2 / 4)) : ℝ) : ℂ)).re := by
  have hsq : hermNorm (z - ((R : ℝ) : ℂ) • u) ^ 2 ≤ (R * ρ) ^ 2 :=
    pow_le_pow_left₀ (hermNorm_nonneg _) hz.2 2
  rw [hermNorm_sq_sub, hz.1, hermNorm_smul, Complex.norm_real, Real.norm_of_nonneg hR.le, hu,
    mul_one, herm_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hsq
  have hre : (herm u z).re = (herm z u).re := by
    rw [herm_conj_symm, Complex.star_def, Complex.conj_re]
  rw [Complex.sub_re, Complex.ofReal_re, hre]
  nlinarith

lemma ball_re_le {u z : Fin 3 → ℂ} {R ρ Δ : ℝ} (hu : hermNorm u = 1)
    (hgap : R * ρ ^ 2 ≤ Δ) (hz : hermNorm z ≤ R - Δ) :
    (herm u z - (((R * (1 - 3 * ρ ^ 2 / 4)) : ℝ) : ℂ)).re ≤ -(R * ρ ^ 2 / 4) := by
  have hcs : (herm u z).re ≤ hermNorm z := by
    calc (herm u z).re ≤ ‖herm u z‖ := Complex.re_le_norm _
      _ ≤ hermNorm u * hermNorm z := norm_herm_le u z
      _ = hermNorm z := by rw [hu, one_mul]
  rw [Complex.sub_re, Complex.ofReal_re]
  linarith

lemma other_cap_re_le {u u' z : Fin 3 → ℂ} {R ρ : ℝ}
    (hu : hermNorm u = 1) (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hsep : 5 * ρ ≤ hermNorm (u - u')) (hz : z ∈ Cap u' R ρ) :
    (herm u z - (((R * (1 - 3 * ρ ^ 2 / 4)) : ℝ) : ℂ)).re ≤ -(R * ρ ^ 2 / 4) := by
  have h1 : 5 * R * ρ ≤ hermNorm (((R : ℝ) : ℂ) • u - ((R : ℝ) : ℂ) • u') := by
    rw [← smul_sub, hermNorm_smul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith
  have htri : hermNorm (((R : ℝ) : ℂ) • u - ((R : ℝ) : ℂ) • u') ≤
      hermNorm (((R : ℝ) : ℂ) • u - z) + hermNorm (z - ((R : ℝ) : ℂ) • u') :=
    hermNorm_sub_triangle _ _ _
  have hsym : hermNorm (((R : ℝ) : ℂ) • u - z) = hermNorm (z - ((R : ℝ) : ℂ) • u) := by
    rw [← neg_sub, hermNorm_neg]
  have hge : 4 * R * ρ ≤ hermNorm (z - ((R : ℝ) : ℂ) • u) := by linarith [hz.2]
  have hsq : (4 * R * ρ) ^ 2 ≤ hermNorm (z - ((R : ℝ) : ℂ) • u) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hge 2
  rw [hermNorm_sq_sub, hz.1, hermNorm_smul, Complex.norm_real, Real.norm_of_nonneg hR.le, hu,
    mul_one, herm_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hsq
  have hre : (herm u z).re = (herm z u).re := by
    rw [herm_conj_symm, Complex.star_def, Complex.conj_re]
  rw [Complex.sub_re, Complex.ofReal_re, hre]
  nlinarith [sq_nonneg ρ]

/-! ### Path length lower bound through the spherical-cap labyrinth -/

def proj3 (z : Fin 4 → ℂ) : Fin 3 → ℂ := fun i => z ⟨i.val, by omega⟩

lemma continuous_hermNorm {ι : Type*} [Fintype ι] : Continuous (hermNorm : (ι → ℂ) → ℝ) := by
  unfold hermNorm
  apply Continuous.sqrt
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

lemma continuous_proj3 : Continuous proj3 :=
  continuous_pi fun i => continuous_apply (⟨i.val, by omega⟩ : Fin 4)

lemma eq_smul_lift3 {z : Fin 4 → ℂ} (hz3 : z 3 ≠ 0) :
    z = z 3 • lift3 ((z 3)⁻¹ • proj3 z) := by
  ext i
  fin_cases i
  · simp [lift3, proj3, mul_inv_cancel_left₀ hz3]
  · simp [lift3, proj3, mul_inv_cancel_left₀ hz3]
  · simp [lift3, proj3, mul_inv_cancel_left₀ hz3]
  · simp [lift3]

private lemma exists_exit_time {x y : Fin 4 → ℂ} (γ : Path x y)
    (hγ_ne : ∀ t, γ t ≠ 0) (h0_3 : γ 0 3 ≠ 0)
    (h0_norm : hermNorm (proj3 (γ 0)) < (1 / 2) * ‖γ 0 3‖) (h1_3 : γ 1 3 = 0) :
    ∃ t_exit : ℝ, 0 < t_exit ∧ t_exit ≤ 1 ∧
      (∀ t ∈ Set.Icc 0 t_exit, γ (Set.projIcc 0 1 zero_le_one t) 3 ≠ 0 ∧
        hermNorm ((γ (Set.projIcc 0 1 zero_le_one t) 3)⁻¹ •
          proj3 (γ (Set.projIcc 0 1 zero_le_one t))) ≤ 1) ∧
      hermNorm ((γ (Set.projIcc 0 1 zero_le_one 0) 3)⁻¹ •
        proj3 (γ (Set.projIcc 0 1 zero_le_one 0))) < 1 / 2 ∧
      hermNorm ((γ (Set.projIcc 0 1 zero_le_one t_exit) 3)⁻¹ •
        proj3 (γ (Set.projIcc 0 1 zero_le_one t_exit))) = 1 := by
  let ιI : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hιI_cont : Continuous ιI := continuous_projIcc
  let φ : ℝ → ℝ := fun t => hermNorm (proj3 (γ (ιI t))) - ‖γ (ιI t) 3‖
  have hφ_cont : Continuous φ :=
    (continuous_hermNorm.comp (continuous_proj3.comp (γ.continuous.comp hιI_cont))).sub
      (((continuous_apply 3).comp (γ.continuous.comp hιI_cont)).norm)
  have hι0 : ιI 0 = 0 := Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
  have hι1 : ιI 1 = 1 := Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
  have hφ0 : φ 0 < 0 := by
    dsimp [φ]; rw [hι0]; have : 0 < ‖γ 0 3‖ := norm_pos_iff.mpr h0_3; linarith
  have hφ1 : 0 < φ 1 := by
    dsimp [φ]; rw [hι1, h1_3, norm_zero, sub_zero]
    apply hermNorm_pos_of_ne_zero
    intro hzero; apply hγ_ne 1; ext i; fin_cases i
    · exact congr_fun hzero 0
    · exact congr_fun hzero 1
    · exact congr_fun hzero 2
    · exact h1_3
  let S_exit : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ φ t}
  have hS_closed : IsClosed S_exit := isClosed_Icc.inter (isClosed_le continuous_const hφ_cont)
  have hS_ne : S_exit.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hφ1.le⟩
  have hS_bdd : BddBelow S_exit := ⟨0, fun t ht => ht.1.1⟩
  set t_exit : ℝ := sInf S_exit
  have hmem : t_exit ∈ S_exit := hS_closed.csInf_mem hS_ne hS_bdd
  have ht_pos : 0 < t_exit := by
    by_contra h; push Not at h
    have h0 : t_exit = 0 := le_antisymm h hmem.1.1
    rw [h0] at hmem; linarith [hmem.2]
  have hφ_lt : ∀ t, 0 ≤ t → t < t_exit → φ t < 0 := by
    intro t ht0 ht_lt; by_contra hge; push Not at hge
    exact (not_le_of_gt ht_lt) (csInf_le hS_bdd ⟨⟨ht0, le_trans ht_lt.le hmem.1.2⟩, hge⟩)
  have hφ_exit : φ t_exit = 0 := by
    apply le_antisymm _ hmem.2
    by_contra hpos; push Not at hpos
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hφ_cont) t_exit hpos
    set t' := max 0 (t_exit - δ / 2)
    have ht'_lt : t' < t_exit := max_lt ht_pos (by linarith)
    have ht'_ball : t' ∈ Metric.ball t_exit δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> [linarith [le_max_right (0 : ℝ) (t_exit - δ / 2)]; linarith]
    have hpos' : 0 < φ t' := hball ht'_ball
    linarith [hφ_lt t' (le_max_left _ _) ht'_lt]
  have hγ3_ne : ∀ t ∈ Set.Icc 0 t_exit, γ (ιI t) 3 ≠ 0 := by
    intro t ht hzero
    have hφt : φ t ≤ 0 := by
      by_cases hteq : t = t_exit
      · rw [hteq, hφ_exit]
      · exact (hφ_lt t ht.1 (lt_of_le_of_ne ht.2 hteq)).le
    dsimp [φ] at hφt; rw [hzero, norm_zero, sub_zero] at hφt
    have hpzero : proj3 (γ (ιI t)) = 0 := (hermNorm_eq_zero_iff _).mp (le_antisymm hφt (hermNorm_nonneg _))
    apply hγ_ne (ιI t); ext i; fin_cases i
    · exact congr_fun hpzero 0
    · exact congr_fun hpzero 1
    · exact congr_fun hpzero 2
    · exact hzero
  refine ⟨t_exit, ht_pos, hmem.1.2, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨hγ3_ne t ht, ?_⟩
    rw [hermNorm_smul, norm_inv, inv_mul_eq_div, div_le_one (norm_pos_iff.mpr (hγ3_ne t ht))]
    by_cases hteq : t = t_exit
    · rw [hteq]; dsimp [φ] at hφ_exit; linarith
    · have := hφ_lt t ht.1 (lt_of_le_of_ne ht.2 hteq); dsimp [φ] at this; linarith
  · change hermNorm ((γ (ιI 0) 3)⁻¹ • proj3 (γ (ιI 0))) < 1 / 2
    rw [hermNorm_smul, norm_inv, inv_mul_eq_div, hι0, div_lt_iff₀ (norm_pos_iff.mpr h0_3)]
    exact h0_norm
  · rw [hermNorm_smul, norm_inv, inv_mul_eq_div,
      div_eq_one_iff_eq (norm_pos_iff.mpr (hγ3_ne t_exit ⟨ht_pos.le, le_rfl⟩)).ne']
    dsimp [φ] at hφ_exit; linarith

private lemma exists_block_intervals {t_exit : ℝ} (ht_pos : 0 < t_exit)
    (rad : ℝ → ℝ) (hrad_cont : ContinuousOn rad (Set.Icc 0 t_exit))
    (hrad0 : rad 0 < 1 / 2) (hrad_exit : rad t_exit = 1) (M : ℕ) (hM_pos : 0 < M) :
    ∃ (t_in t_out : ℕ → ℝ),
      (∀ b < M, t_in b ∈ Set.Icc 0 (t_out b) ∧ t_out b ∈ Set.Icc 0 t_exit ∧
        rad (t_in b) = 1 / 2 + (b : ℝ) / (2 * (M : ℝ)) ∧
        rad (t_out b) = 1 / 2 + ((b : ℝ) + 1) / (2 * (M : ℝ))) ∧
      (∀ b, b + 1 < M → t_out b ≤ t_in (b + 1)) := by
  have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
  let r_lo : ℕ → ℝ := fun b => 1 / 2 + (b : ℝ) / (2 * (M : ℝ))
  let r_hi : ℕ → ℝ := fun b => 1 / 2 + ((b : ℝ) + 1) / (2 * (M : ℝ))
  let S_out : ℕ → Set ℝ := fun b => {t ∈ Set.Icc 0 t_exit | r_hi b ≤ rad t}
  let t_out : ℕ → ℝ := fun b => sInf (S_out b)
  have ht_out_props : ∀ b < M, t_out b ∈ Set.Icc 0 t_exit ∧ rad (t_out b) = r_hi b := by
    intro b hb
    have hrhi_le : r_hi b ≤ 1 := by
      dsimp [r_hi]
      have hb1 : ((b : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hb
      have : ((b : ℝ) + 1) / (2 * (M : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hne : (S_out b).Nonempty := ⟨t_exit, ⟨ht_pos.le, le_rfl⟩, by rw [hrad_exit]; exact hrhi_le⟩
    have hbdd : BddBelow (S_out b) := ⟨0, fun t ht => ht.1.1⟩
    have hclosed : IsClosed (S_out b) := by
      have h1 : S_out b = Set.Icc 0 t_exit ∩ (rad ⁻¹' Set.Ici (r_hi b)) := rfl
      rw [h1]
      exact hrad_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hmem : t_out b ∈ S_out b := hclosed.csInf_mem hne hbdd
    refine ⟨hmem.1, le_antisymm ?_ hmem.2⟩
    have hgt0 : 0 < t_out b := by
      by_contra hle0; push Not at hle0
      have h0 : t_out b = 0 := le_antisymm hle0 hmem.1.1
      rw [h0] at hmem
      have hpos : 0 < ((b : ℝ) + 1) / (2 * (M : ℝ)) := by positivity
      have h2 : 1 / 2 + ((b : ℝ) + 1) / (2 * (M : ℝ)) ≤ rad 0 := hmem.2
      linarith [h2, hrad0]
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hrad_cont (t_out b) hmem.1)
      (rad (t_out b) - r_hi b) (by linarith)
    set t' := max 0 (t_out b - δ / 2)
    have ht'_lt : t' < t_out b := max_lt hgt0 (by linarith)
    have ht'_mem : t' ∈ Set.Icc 0 t_exit := ⟨le_max_left _ _, max_le ht_pos.le (by linarith [hmem.1.2])⟩
    have ht'_dist : dist t' (t_out b) < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> [linarith [le_max_right (0 : ℝ) (t_out b - δ / 2)]; linarith]
    have hrad_t' : r_hi b < rad t' := by
      have := hδ ht'_mem ht'_dist; rw [Real.dist_eq, abs_lt] at this; linarith
    exact (not_le_of_gt ht'_lt) (csInf_le hbdd ⟨ht'_mem, hrad_t'.le⟩)
  let S_in : ℕ → Set ℝ := fun b => {t ∈ Set.Icc 0 (t_out b) | rad t ≤ r_lo b}
  let t_in : ℕ → ℝ := fun b => sSup (S_in b)
  have ht_in_props : ∀ b < M, t_in b ∈ Set.Icc 0 (t_out b) ∧ rad (t_in b) = r_lo b := by
    intro b hb
    obtain ⟨hout_mem, hout_rad⟩ := ht_out_props b hb
    have hrlo_ge : 1 / 2 ≤ r_lo b := by
      dsimp [r_lo]
      have hnn : 0 ≤ (b : ℝ) / (2 * (M : ℝ)) := by positivity
      linarith
    have hne : (S_in b).Nonempty := ⟨0, ⟨le_rfl, hout_mem.1⟩, le_trans hrad0.le hrlo_ge⟩
    have hbdd : BddAbove (S_in b) := ⟨t_out b, fun t ht => ht.1.2⟩
    have hclosed : IsClosed (S_in b) := by
      have hsub : Set.Icc 0 (t_out b) ⊆ Set.Icc 0 t_exit := fun t ht => ⟨ht.1, le_trans ht.2 hout_mem.2⟩
      exact (hrad_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hmem : t_in b ∈ S_in b := hclosed.csSup_mem hne hbdd
    refine ⟨hmem.1, le_antisymm hmem.2 ?_⟩
    have hlt_out : t_in b < t_out b := by
      by_contra hge; push Not at hge
      have heq : t_in b = t_out b := le_antisymm hmem.1.2 hge
      have hmem2 : rad (t_in b) ≤ r_lo b := hmem.2
      rw [heq, hout_rad] at hmem2
      have : r_lo b < r_hi b := by
        dsimp [r_lo, r_hi]; rw [add_lt_add_iff_left]
        apply div_lt_div_of_pos_right _ (by positivity); linarith
      linarith
    by_contra hlt; push Not at hlt
    have hmem_exit : t_in b ∈ Set.Icc 0 t_exit := ⟨hmem.1.1, le_trans hmem.1.2 hout_mem.2⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hrad_cont (t_in b) hmem_exit)
      (r_lo b - rad (t_in b)) (by linarith)
    set t' := min (t_out b) (t_in b + δ / 2)
    have ht'_gt : t_in b < t' := lt_min hlt_out (by linarith)
    have ht'_mem_out : t' ∈ Set.Icc 0 (t_out b) := ⟨le_min hout_mem.1 (by linarith [hmem.1.1]), min_le_left _ _⟩
    have ht'_mem_exit : t' ∈ Set.Icc 0 t_exit := ⟨ht'_mem_out.1, le_trans ht'_mem_out.2 hout_mem.2⟩
    have ht'_dist : dist t' (t_in b) < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> [linarith; linarith [min_le_right (t_out b) (t_in b + δ / 2)]]
    have hrad_t' : rad t' < r_lo b := by
      have := hδ ht'_mem_exit ht'_dist; rw [Real.dist_eq, abs_lt] at this; linarith
    exact (not_le_of_gt ht'_gt) (le_csSup hbdd ⟨ht'_mem_out, hrad_t'.le⟩)
  refine ⟨t_in, t_out, fun b hb => ?_, fun b hb1 => ?_⟩
  · obtain ⟨ho1, ho2⟩ := ht_out_props b hb
    obtain ⟨hi1, hi2⟩ := ht_in_props b hb
    exact ⟨hi1, ho1, hi2, ho2⟩
  · have hb : b < M := Nat.lt_of_succ_lt hb1
    obtain ⟨hout_b, hrad_out_b⟩ := ht_out_props b hb
    obtain ⟨hout_b1, hrad_out_b1⟩ := ht_out_props (b + 1) hb1
    have hout_le : t_out b ≤ t_out (b + 1) := by
      apply csInf_le ⟨0, fun t ht => ht.1.1⟩
      refine ⟨hout_b1, ?_⟩
      rw [hrad_out_b1]; dsimp [r_hi]
      have : ((b : ℝ) + 1) ≤ (((b + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
      linarith [div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * M)]
    have hmem_in : t_out b ∈ S_in (b + 1) := by
      refine ⟨⟨hout_b.1, hout_le⟩, ?_⟩
      rw [hrad_out_b]; dsimp [r_hi, r_lo]; push_cast; exact le_rfl
    exact le_csSup ⟨t_out (b + 1), fun t ht => ht.1.2⟩ hmem_in

lemma labyrinth_pathLength_ge
    (c : ℕ) (hc_pos : 0 < c)
    (M : ℕ) (hM : 512 * c ≤ M)
    (m : ℕ) (hm : 20 ≤ m)
    (hρ_ge : 1 / (2 * Real.sqrt (2 * (M : ℝ) * (c : ℝ))) ≤ 6 / (m : ℝ))
    (colEquiv : Fin c ≃ Color)
    {x y : Fin 4 → ℂ} (γ : Path x y)
    (hγ_ne : ∀ t, γ t ≠ 0)
    (h0_3 : γ 0 3 ≠ 0)
    (h0_norm : hermNorm (proj3 (γ 0)) < (1 / 2) * ‖γ 0 3‖)
    (h1_3 : γ 1 3 = 0)
    (h_avoid : ∀ t : unitInterval, γ t 3 ≠ 0 →
      ∀ (b : Fin M) (j : Fin c),
        let s : ℕ := b.val * c + j.val
        let R : ℝ := 1 / 2 + ((s : ℝ) + 1) / (2 * ((M * c : ℕ) : ℝ))
        ∀ u ∈ centers m (colEquiv j),
          (γ t 3)⁻¹ • proj3 (γ t) ∉ Cap u R (6 / (m : ℝ))) :
    ENNReal.ofReal ((M : ℝ) * (6 / (m : ℝ)) / 16) ≤ pathLength γ := by
  have hM_pos : 0 < M := by omega
  have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
  have hc_real : (0 : ℝ) < (c : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set ρ : ℝ := 6 / (m : ℝ)
  have hρ_pos : 0 < ρ := by positivity
  let ιI : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hιI_cont : Continuous ιI := continuous_projIcc
  obtain ⟨t_exit, ht_pos, ht_le1, h_exit_props, hrad0, hrad_exit⟩ :=
    exists_exit_time γ hγ_ne h0_3 h0_norm h1_3
  let aff : ℝ → Fin 3 → ℂ := fun t => (γ (ιI t) 3)⁻¹ • proj3 (γ (ιI t))
  let rad : ℝ → ℝ := fun t => hermNorm (aff t)
  have hrad_cont : ContinuousOn rad (Set.Icc 0 t_exit) := by
    have hnum : ContinuousOn (fun t => hermNorm (proj3 (γ (ιI t)))) (Set.Icc 0 t_exit) :=
      (continuous_hermNorm.comp (continuous_proj3.comp (γ.continuous.comp hιI_cont))).continuousOn
    have hden : ContinuousOn (fun t => ‖γ (ιI t) 3‖) (Set.Icc 0 t_exit) :=
      (((continuous_apply 3).comp (γ.continuous.comp hιI_cont)).norm).continuousOn
    refine (hnum.div hden fun t ht => norm_ne_zero_iff.mpr (h_exit_props t ht).1).congr fun t _ => ?_
    dsimp [rad, aff]; rw [hermNorm_smul, norm_inv, inv_mul_eq_div]
  obtain ⟨t_in, t_out, hblock, ht_chain⟩ :=
    exists_block_intervals ht_pos rad hrad_cont hrad0 hrad_exit M hM_pos
  have hstep_small_base : 1 / (2 * (M : ℝ)) ≤ ρ / 8 := by
    have hM_ge : (512 : ℝ) * (c : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hprod_pos : 0 < 2 * (M : ℝ) * (c : ℝ) := by positivity
    have hsqrt_le : 4 * Real.sqrt (2 * (M : ℝ) * (c : ℝ)) ≤ (M : ℝ) / 4 := by
      have hsq : (4 * Real.sqrt (2 * (M : ℝ) * (c : ℝ))) ^ 2 ≤ ((M : ℝ) / 4) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hprod_pos.le]
        have h1 : (M : ℝ) * ((512 : ℝ) * (c : ℝ)) ≤ (M : ℝ) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hM_ge hM_real.le
        have h2 : (4 : ℝ) ^ 2 * (2 * (M : ℝ) * (c : ℝ)) = 32 * ((M : ℝ) * (c : ℝ)) := by ring
        have h3 : ((M : ℝ) / 4) ^ 2 = (M : ℝ) * (M : ℝ) / 16 := by ring
        linarith
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    have h1 : 1 / (2 * (M : ℝ)) ≤ 1 / (16 * Real.sqrt (2 * (M : ℝ) * (c : ℝ))) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have h2 : 1 / (16 * Real.sqrt (2 * (M : ℝ) * (c : ℝ))) ≤ ρ / 8 := by
      have heq : 1 / (16 * Real.sqrt (2 * (M : ℝ) * (c : ℝ))) =
          (1 / (2 * Real.sqrt (2 * (M : ℝ) * (c : ℝ)))) / 8 := by ring
      rw [heq]; exact div_le_div_of_nonneg_right hρ_ge (by norm_num)
    exact le_trans h1 h2
  have hexists_tau : ∀ b : Fin M, ∃ τ : ℝ, t_in b.val ≤ τ ∧ τ ≤ t_out b.val ∧
      ρ / 16 ≤ fsDist (γ (ιI τ)) (γ (ιI (t_in b.val))) := by
    intro b
    obtain ⟨hin_mem, hout_mem, hin_rad, hout_rad⟩ := hblock b.val b.isLt
    set rlo : ℝ := 1 / 2 + (b.val : ℝ) / (2 * (M : ℝ))
    set rhi : ℝ := 1 / 2 + ((b.val : ℝ) + 1) / (2 * (M : ℝ))
    have hrlo_pos : 0 < rlo := by
      dsimp [rlo]
      have hnn : 0 ≤ (b.val : ℝ) / (2 * (M : ℝ)) := by positivity
      linarith
    let xb : Fin 3 → ℂ := ((rlo : ℂ)⁻¹) • aff (t_in b.val)
    have hxb_norm : hermNorm xb = 1 := by
      dsimp [xb]
      rw [hermNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hrlo_pos.le]
      change rlo⁻¹ * rad (t_in b.val) = 1
      rw [hin_rad, inv_mul_cancel₀ hrlo_pos.ne']
    obtain ⟨col, u, hu_mem, hxb_u⟩ := centers_cover hm hxb_norm
    have hu_unit : hermNorm u = 1 := centers_unit hm col hu_mem
    let j : Fin c := colEquiv.symm col
    let s : ℕ := b.val * c + j.val
    let R : ℝ := 1 / 2 + ((s : ℝ) + 1) / (2 * ((M * c : ℕ) : ℝ))
    have hR_lo : rlo < R := by
      dsimp [rlo, R, s]; push_cast
      rw [add_lt_add_iff_left, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : (b.val : ℝ) * (2 * ((M : ℝ) * (c : ℝ))) = (b.val : ℝ) * (c : ℝ) * (2 * (M : ℝ)) := by ring
      have h2 : 0 < ((j.val : ℝ) + 1) * (2 * (M : ℝ)) := by positivity
      have h3 : ((b.val : ℝ) * (c : ℝ) + (j.val : ℝ) + 1) * (2 * (M : ℝ)) =
          (b.val : ℝ) * (c : ℝ) * (2 * (M : ℝ)) + ((j.val : ℝ) + 1) * (2 * (M : ℝ)) := by ring
      linarith
    have hR_hi : R ≤ rhi := by
      dsimp [rhi, R, s]; push_cast
      rw [add_le_add_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
      have hj : ((j.val : ℝ) + 1) ≤ (c : ℝ) := by exact_mod_cast j.isLt
      have hmul := mul_le_mul_of_nonneg_right hj (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))
      have h1 : ((b.val : ℝ) * (c : ℝ) + (j.val : ℝ) + 1) * (2 * (M : ℝ)) =
          (b.val : ℝ) * (c : ℝ) * (2 * (M : ℝ)) + ((j.val : ℝ) + 1) * (2 * (M : ℝ)) := by ring
      have h2 : ((b.val : ℝ) + 1) * (2 * ((M : ℝ) * (c : ℝ))) =
          (b.val : ℝ) * (c : ℝ) * (2 * (M : ℝ)) + (c : ℝ) * (2 * (M : ℝ)) := by ring
      linarith
    have hR_ge_half : 1 / 2 ≤ R := by
      dsimp [R]
      have hnn : 0 ≤ ((s : ℝ) + 1) / (2 * ((M * c : ℕ) : ℝ)) := by positivity
      linarith
    have hsub_icc : Set.Icc (t_in b.val) (t_out b.val) ⊆ Set.Icc 0 t_exit :=
      fun t ht => ⟨le_trans hin_mem.1 ht.1, le_trans ht.2 hout_mem.2⟩
    obtain ⟨τ, hτ_mem, hτ_rad⟩ : R ∈ rad '' Set.Icc (t_in b.val) (t_out b.val) :=
      intermediate_value_Icc hin_mem.2 (hrad_cont.mono hsub_icc) (by rw [hin_rad, hout_rad]; exact ⟨hR_lo.le, hR_hi⟩)
    have hτ_exit : τ ∈ Set.Icc 0 t_exit := hsub_icc hτ_mem
    have hin_exit : t_in b.val ∈ Set.Icc 0 t_exit := ⟨hin_mem.1, le_trans hin_mem.2 hout_mem.2⟩
    have hτ_far : R * ρ < hermNorm (aff τ - ((R : ℝ) : ℂ) • u) := by
      by_contra hle; push Not at hle
      exact h_avoid (ιI τ) (h_exit_props τ hτ_exit).1 b j u
        (by rw [colEquiv.apply_symm_apply col]; exact hu_mem) ⟨hτ_rad, hle⟩
    have hin_near : hermNorm (aff (t_in b.val) - ((R : ℝ) : ℂ) • u) ≤ 3 / 4 * (R * ρ) := by
      have hcr_ne : ((rlo : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrlo_pos.ne'
      have haff_eq : aff (t_in b.val) = ((rlo : ℝ) : ℂ) • xb := by
        ext i; change (aff (t_in b.val)) i = ((rlo : ℝ) : ℂ) * (((rlo : ℝ) : ℂ)⁻¹ * (aff (t_in b.val)) i)
        rw [← mul_assoc, mul_inv_cancel₀ hcr_ne, one_mul]
      have hpart1 : hermNorm (aff (t_in b.val) - ((rlo : ℝ) : ℂ) • u) ≤ rlo * (ρ / 2) := by
        have hsub : aff (t_in b.val) - ((rlo : ℝ) : ℂ) • u = ((rlo : ℝ) : ℂ) • (xb - u) := by
          rw [haff_eq]; ext i; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
        rw [hsub, hermNorm_smul, Complex.norm_real, Real.norm_of_nonneg hrlo_pos.le]
        have h3 : 3 / (m : ℝ) = ρ / 2 := by dsimp [ρ]; ring
        rw [← h3]; exact mul_le_mul_of_nonneg_left hxb_u hrlo_pos.le
      have hpart2 : hermNorm (((rlo : ℝ) : ℂ) • u - ((R : ℝ) : ℂ) • u) ≤ 1 / (2 * (M : ℝ)) := by
        have hsub : ((rlo : ℝ) : ℂ) • u - ((R : ℝ) : ℂ) • u = (((rlo - R : ℝ) : ℂ)) • u := by
          ext i; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul]
        rw [hsub, hermNorm_smul, hu_unit, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm, abs_of_pos (sub_pos.mpr hR_lo)]
        have hr_diff : rhi - rlo = 1 / (2 * (M : ℝ)) := by dsimp [rhi, rlo]; ring
        linarith
      have htri := hermNorm_sub_triangle (aff (t_in b.val)) (((rlo : ℝ) : ℂ) • u) (((R : ℝ) : ℂ) • u)
      have hrlR : rlo * (ρ / 2) ≤ R * (ρ / 2) := mul_le_mul_of_nonneg_right hR_lo.le (by positivity)
      have hstep : 1 / (2 * (M : ℝ)) ≤ 1 / 4 * (R * ρ) := by
        have : (1 / 2 : ℝ) * ρ ≤ R * ρ := mul_le_mul_of_nonneg_right hR_ge_half hρ_pos.le
        linarith
      linarith
    have hjump : ρ / 8 ≤ hermNorm (aff τ - aff (t_in b.val)) := by
      have htri := hermNorm_sub_triangle (aff τ) (aff (t_in b.val)) (((R : ℝ) : ℂ) • u)
      have hhalf : (1 / 2 : ℝ) * ρ ≤ R * ρ := mul_le_mul_of_nonneg_right hR_ge_half hρ_pos.le
      linarith
    refine ⟨τ, hτ_mem.1, hτ_mem.2, ?_⟩
    rw [eq_smul_lift3 (h_exit_props τ hτ_exit).1, eq_smul_lift3 (h_exit_props (t_in b.val) hin_exit).1,
      fsDist_smul_left (h_exit_props τ hτ_exit).1, fsDist_smul_right (h_exit_props (t_in b.val) hin_exit).1]
    have hlift := fsDist_lift3_ge (h_exit_props τ hτ_exit).2 (h_exit_props (t_in b.val) hin_exit).2
    linarith
  choose τ hτ_ge hτ_le hτ_dist using hexists_tau
  -- Assemble monotone sequence u : ℕ → unitInterval of length 2 * M
  let seq : ℕ → unitInterval := fun k =>
    if hk : k < 2 * M then
      if k % 2 = 0 then ιI (t_in (k / 2))
      else ιI (τ ⟨k / 2, by omega⟩)
    else 1
  have hιI_mono : Monotone ιI := fun a b hab => by
    change max 0 (min 1 a) ≤ max 0 (min 1 b)
    exact max_le_max_left 0 (min_le_min_left 1 hab)
  have hseq_mono : Monotone seq := by
    have hstep : ∀ k : ℕ, seq k ≤ seq (k + 1) := by
      intro k
      dsimp [seq]
      split_ifs with h1 h2 h3 h4
      · omega
      · have hdiv : (k + 1) / 2 = k / 2 := by omega
        have hb : k / 2 < M := by omega
        have heq : (⟨(k + 1) / 2, by omega⟩ : Fin M) = ⟨k / 2, hb⟩ := Fin.ext hdiv
        rw [heq]; exact hιI_mono (hτ_ge ⟨k / 2, hb⟩)
      · exact (ιI _).2.2
      · have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        have hb1 : k / 2 + 1 < M := by omega
        have hb : k / 2 < M := by omega
        rw [hdiv]; exact hιI_mono (le_trans (hτ_le ⟨k / 2, hb⟩) (ht_chain (k / 2) hb1))
      · omega
      · exact (ιI _).2.2
      · omega
      · omega
      · exact le_rfl
    exact monotone_nat_of_le_succ hstep
  unfold pathLength
  refine le_trans ?_ (le_iSup_of_le (2 * M) (le_iSup_of_le seq (le_iSup_of_le hseq_mono le_rfl)))
  have hpair : ∀ n : ℕ,
      (∑ b ∈ Finset.range n, ENNReal.ofReal (fsDist (γ (seq (2 * b + 1))) (γ (seq (2 * b))))) ≤
        ∑ i ∈ Finset.range (2 * n), ENNReal.ofReal (fsDist (γ (seq (i + 1))) (γ (seq i))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      calc (∑ b ∈ Finset.range n, ENNReal.ofReal (fsDist (γ (seq (2 * b + 1))) (γ (seq (2 * b))))) +
            ENNReal.ofReal (fsDist (γ (seq (2 * n + 1))) (γ (seq (2 * n))))
          ≤ (∑ i ∈ Finset.range (2 * n), ENNReal.ofReal (fsDist (γ (seq (i + 1))) (γ (seq i)))) +
            ENNReal.ofReal (fsDist (γ (seq (2 * n + 1))) (γ (seq (2 * n)))) := add_le_add ih le_rfl
        _ ≤ _ := le_self_add
  have hsum_ge : (∑ _b ∈ Finset.range M, ENNReal.ofReal (ρ / 16)) ≤
      ∑ i ∈ Finset.range (2 * M), ENNReal.ofReal (fsDist (γ (seq (i + 1))) (γ (seq i))) := by
    refine le_trans ?_ (hpair M)
    refine Finset.sum_le_sum fun b hb => ?_
    rw [Finset.mem_range] at hb
    apply ENNReal.ofReal_le_ofReal
    have hseq0 : seq (2 * b) = ιI (t_in b) := by
      have hlt : 2 * b < 2 * M := by omega
      have hdiv : (2 * b) / 2 = b := by omega
      simp [seq, hlt, hdiv]
    have hseq1 : seq (2 * b + 1) = ιI (τ ⟨b, hb⟩) := by
      have hlt : 2 * b + 1 < 2 * M := by omega
      have hdiv : (2 * b + 1) / 2 = b := by omega
      simp [seq, hlt, hdiv]
    rw [hseq0, hseq1]
    exact hτ_dist ⟨b, hb⟩
  refine le_trans ?_ hsum_ge
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf; exact le_rfl

end Labyrinth

/-! ### Module 4: Inductive Taylor-Exponential Polynomial `P ∈ ℂ[z₀, z₁, z₂]` -/

section TaylorLabyrinthPoly

open Classical

noncomputable def linPoly (u : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ i : Fin 3, MvPolynomial.C (star (u i)) * MvPolynomial.X i

lemma eval_linPoly (u z : Fin 3 → ℂ) : MvPolynomial.eval z (linPoly u) = herm u z := by
  simp only [linPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, herm]

lemma exists_taylor_exp_approx {K δ : ℝ} (_hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ w : ℂ, ‖w‖ ≤ K →
      ‖Complex.exp w - ∑ k ∈ Finset.range N, w ^ k / (k.factorial : ℂ)‖ ≤ δ := by
  have hsumK : HasSum (fun k : ℕ => K ^ k / (k.factorial : ℝ)) (Real.exp K) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_mul_inv] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) K
  have htend := hsumK.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend δ hδ
  refine ⟨N, fun w hw => ?_⟩
  have hsumW : HasSum (fun k : ℕ => w ^ k / (k.factorial : ℂ)) (Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [div_eq_mul_inv] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) w
  have hsumW_s : Summable (fun k : ℕ => w ^ k / (k.factorial : ℂ)) := hsumW.summable
  have hsumK_s : Summable (fun k : ℕ => K ^ k / (k.factorial : ℝ)) := hsumK.summable
  have htailW : Complex.exp w - ∑ k ∈ Finset.range N, w ^ k / (k.factorial : ℂ) =
      ∑' k : ℕ, w ^ (k + N) / ((k + N).factorial : ℂ) := by
    have hsplit := hsumW_s.sum_add_tsum_nat_add N
    rw [hsumW.tsum_eq] at hsplit
    exact (eq_sub_of_add_eq' hsplit).symm
  have htailK : Real.exp K - ∑ k ∈ Finset.range N, K ^ k / (k.factorial : ℝ) =
      ∑' k : ℕ, K ^ (k + N) / ((k + N).factorial : ℝ) := by
    have hsplit := hsumK_s.sum_add_tsum_nat_add N
    rw [hsumK.tsum_eq] at hsplit
    exact (eq_sub_of_add_eq' hsplit).symm
  have hsumW_norm : Summable (fun k : ℕ => ‖w ^ (k + N) / ((k + N).factorial : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (hsumK_s.comp_injective (add_left_injective N))
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (Nat.cast_nonneg _)
  rw [htailW]
  calc ‖∑' k : ℕ, w ^ (k + N) / ((k + N).factorial : ℂ)‖
      ≤ ∑' k : ℕ, ‖w ^ (k + N) / ((k + N).factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsumW_norm
    _ ≤ ∑' k : ℕ, K ^ (k + N) / ((k + N).factorial : ℝ) := by
        apply Summable.tsum_le_tsum _ hsumW_norm (hsumK_s.comp_injective (add_left_injective N))
        intro k
        rw [norm_div, norm_pow, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (Nat.cast_nonneg _)
    _ = Real.exp K - ∑ k ∈ Finset.range N, K ^ k / (k.factorial : ℝ) := htailK.symm
    _ ≤ |∑ k ∈ Finset.range N, K ^ k / (k.factorial : ℝ) - Real.exp K| := by
        rw [abs_sub_comm]; exact le_abs_self _
    _ ≤ δ := le_of_lt (by simpa [Real.dist_eq] using hN N le_rfl)

lemma exists_layer_poly
    (F : Finset (Fin 3 → ℂ))
    (R ρ Δ bound η : ℝ)
    (hR_pos : 0 < R) (hR_le : R ≤ 1) (hρ_pos : 0 < ρ) (hgap : R * ρ ^ 2 ≤ Δ)
    (hη_pos : 0 < η) (hbound_nn : 0 ≤ bound)
    (hF_unit : ∀ u ∈ F, hermNorm u = 1)
    (hF_sep : ∀ u ∈ F, ∀ u' ∈ F, u ≠ u' → 5 * ρ ≤ hermNorm (u - u')) :
    ∃ Q : MvPolynomial (Fin 3) ℂ,
      (∀ z : Fin 3 → ℂ, hermNorm z ≤ R - Δ → ‖MvPolynomial.eval z Q‖ ≤ η) ∧
      (∀ u ∈ F, ∀ z ∈ Cap u R ρ, bound ≤ ‖MvPolynomial.eval z Q‖) := by
  by_cases hF_empty : F = ∅
  · refine ⟨0, fun z _ => by simp [hη_pos.le], fun u hu => by rw [hF_empty] at hu; simp at hu⟩
  have hF_card_pos : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF_empty)
  set δ : ℝ := R * ρ ^ 2 / 4
  have hδ_pos : 0 < δ := by positivity
  set c₀ : ℝ := R * (1 - 3 * ρ ^ 2 / 4)
  -- Choose λ > 0 large enough
  let A : ℝ := max (2 * (F.card : ℝ) / η) (bound + η + 1)
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let lam : ℝ := (Real.log A + 1) / δ
  have hlam_pos : 0 < lam := by
    have hlog : 0 < Real.log A + 1 := by
      have : 1 ≤ A := le_trans (by linarith) (le_max_right _ _)
      linarith [Real.log_nonneg this]
    positivity
  have hexp_pos_ge : A ≤ Real.exp (lam * δ) := by
    have h1 : lam * δ = Real.log A + 1 := div_mul_cancel₀ _ hδ_pos.ne'
    rw [h1]
    calc A = Real.exp (Real.log A) := (Real.exp_log hA_pos).symm
      _ ≤ Real.exp (Real.log A + 1) := Real.exp_le_exp.mpr (by linarith)
  have hexp_neg_le : (F.card : ℝ) * Real.exp (-(lam * δ)) ≤ η / 2 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    have hA1 : 2 * (F.card : ℝ) / η ≤ A := le_max_left _ _
    have hA2 : 2 * (F.card : ℝ) / η ≤ Real.exp (lam * δ) := le_trans hA1 hexp_pos_ge
    rw [div_le_iff₀ hη_pos] at hA2
    linarith
  -- Uniform bound K on ‖lam * (herm u z - c₀)‖ for hermNorm z ≤ 1
  set K : ℝ := lam * (1 + |c₀|)
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨N, hN⟩ := exists_taylor_exp_approx hK_nn (show 0 < η / (2 * (F.card : ℝ)) by positivity)
  let Q : MvPolynomial (Fin 3) ℂ :=
    ∑ u ∈ F, ∑ k ∈ Finset.range N,
      MvPolynomial.C ((k.factorial : ℂ)⁻¹) *
        (MvPolynomial.C (lam : ℂ) * (linPoly u - MvPolynomial.C (c₀ : ℂ))) ^ k
  have hQ_eval : ∀ z : Fin 3 → ℂ, MvPolynomial.eval z Q =
      ∑ u ∈ F, ∑ k ∈ Finset.range N,
        ((lam : ℂ) * (herm u z - (c₀ : ℂ))) ^ k / (k.factorial : ℂ) := by
    intro z
    simp only [Q, map_sum, map_mul, map_pow, map_sub, MvPolynomial.eval_C, eval_linPoly,
      div_eq_inv_mul]
  have hQ_approx : ∀ z : Fin 3 → ℂ, hermNorm z ≤ 1 →
      ‖MvPolynomial.eval z Q - ∑ u ∈ F, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ)))‖ ≤ η / 2 := by
    intro z hz1
    rw [hQ_eval, ← Finset.sum_sub_distrib]
    calc ‖∑ u ∈ F, ((∑ k ∈ Finset.range N, ((lam : ℂ) * (herm u z - (c₀ : ℂ))) ^ k / (k.factorial : ℂ)) -
            Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ))))‖
        ≤ ∑ u ∈ F, ‖(∑ k ∈ Finset.range N, ((lam : ℂ) * (herm u z - (c₀ : ℂ))) ^ k / (k.factorial : ℂ)) -
            Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _u ∈ F, η / (2 * (F.card : ℝ)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [norm_sub_rev]
          apply hN
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
          apply mul_le_mul_of_nonneg_left _ hlam_pos.le
          calc ‖herm u z - (c₀ : ℂ)‖ ≤ ‖herm u z‖ + ‖(c₀ : ℂ)‖ := norm_sub_le _ _
            _ ≤ hermNorm u * hermNorm z + |c₀| := by
                rw [Complex.norm_real, Real.norm_eq_abs]
                exact add_le_add (norm_herm_le u z) le_rfl
            _ ≤ 1 + |c₀| := by rw [hF_unit u hu, one_mul]; linarith
      _ = η / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp [hF_card_pos.ne']
  refine ⟨Q, ?_, ?_⟩
  · -- Small on B̄(0, R - Δ)
    intro z hz
    have hΔ_nn : 0 ≤ Δ := le_trans (by positivity) hgap
    have hz1 : hermNorm z ≤ 1 := by linarith
    have hexp_sum : ‖∑ u ∈ F, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ)))‖ ≤ η / 2 := by
      calc ‖∑ u ∈ F, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ)))‖
          ≤ ∑ u ∈ F, ‖Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _u ∈ F, Real.exp (-(lam * δ)) := by
            refine Finset.sum_le_sum fun u hu => ?_
            rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
            apply Real.exp_le_exp.mpr
            have hre := ball_re_le (hF_unit u hu) hgap hz
            change (herm u z - (c₀ : ℂ)).re ≤ -δ at hre
            nlinarith
        _ = (F.card : ℝ) * Real.exp (-(lam * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ η / 2 := hexp_neg_le
    have htri := norm_add_le
      (MvPolynomial.eval z Q - ∑ u ∈ F, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ))))
      (∑ u ∈ F, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ))))
    rw [sub_add_cancel] at htri
    linarith [hQ_approx z hz1]
  · -- Large on each cap Cap u₀ R ρ
    intro u₀ hu₀ z hz
    have hz1 : hermNorm z ≤ 1 := by rw [hz.1]; exact hR_le
    have hmain : A ≤ ‖Complex.exp ((lam : ℂ) * (herm u₀ z - (c₀ : ℂ)))‖ := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hre := cap_re_ge (hF_unit u₀ hu₀) hR_pos hz
      change δ ≤ (herm u₀ z - (c₀ : ℂ)).re at hre
      exact le_trans hexp_pos_ge (Real.exp_le_exp.mpr (by nlinarith))
    have hrest : ‖∑ u ∈ F.erase u₀, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ)))‖ ≤ η / 2 := by
      calc ‖∑ u ∈ F.erase u₀, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ)))‖
          ≤ ∑ u ∈ F.erase u₀, ‖Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _u ∈ F.erase u₀, Real.exp (-(lam * δ)) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have huF : u ∈ F := Finset.mem_of_mem_erase hu
            have hune : u ≠ u₀ := Finset.ne_of_mem_erase hu
            rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
            apply Real.exp_le_exp.mpr
            have hre := other_cap_re_le (hF_unit u huF) hR_pos hρ_pos.le (hF_sep u huF u₀ hu₀ hune) hz
            change (herm u z - (c₀ : ℂ)).re ≤ -δ at hre
            nlinarith
        _ = ((F.erase u₀).card : ℝ) * Real.exp (-(lam * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (F.card : ℝ) * Real.exp (-(lam * δ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact_mod_cast Finset.card_erase_le
        _ ≤ η / 2 := hexp_neg_le
    have hsplit : ∑ u ∈ F, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ))) =
        Complex.exp ((lam : ℂ) * (herm u₀ z - (c₀ : ℂ))) +
        ∑ u ∈ F.erase u₀, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ))) :=
      (Finset.add_sum_erase _ _ hu₀).symm
    have hexp_ge : A - η / 2 ≤ ‖∑ u ∈ F, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ)))‖ := by
      rw [hsplit]
      have htri := norm_sub_norm_le
        (Complex.exp ((lam : ℂ) * (herm u₀ z - (c₀ : ℂ))))
        (-(∑ u ∈ F.erase u₀, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ)))))
      rw [sub_neg_eq_add, norm_neg] at htri
      linarith
    have hQ_ge : A - η ≤ ‖MvPolynomial.eval z Q‖ := by
      have htri := norm_sub_norm_le
        (∑ u ∈ F, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ))))
        (∑ u ∈ F, Complex.exp ((lam : ℂ) * (herm u z - (c₀ : ℂ))) - MvPolynomial.eval z Q)
      rw [sub_sub_cancel, norm_sub_rev] at htri
      linarith [hQ_approx z hz1]
    have hA2 : bound + η + 1 ≤ A := le_max_right _ _
    linarith

lemma mvPolynomial_continuous {ι : Type*} (P : MvPolynomial ι ℂ) :
    Continuous (fun z : ι → ℂ => MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have hfun : (fun z : ι → ℂ => MvPolynomial.eval z (p + q)) =
        fun z => MvPolynomial.eval z p + MvPolynomial.eval z q := by ext z; simp
    rw [hfun]
    exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun z : ι → ℂ => MvPolynomial.eval z (p * MvPolynomial.X i)) =
        fun z => MvPolynomial.eval z p * z i := by ext z; simp
    rw [hfun]
    exact hp.mul (continuous_apply i)

lemma exists_labyrinth_poly
    (c : ℕ) (hc_pos : 0 < c)
    (M : ℕ) (hM_pos : 0 < M)
    (m : ℕ) (hm : 20 ≤ m)
    (hρ_sq : (6 / (m : ℝ)) ^ 2 ≤ 1 / (2 * ((M * c : ℕ) : ℝ)))
    (colEquiv : Fin c ≃ Color) :
    ∃ P : MvPolynomial (Fin 3) ℂ,
      (∀ z : Fin 3 → ℂ, hermNorm z ≤ 1 / 4 → ‖MvPolynomial.eval z P - z 0‖ ≤ 1 / 16) ∧
      (∀ (b : Fin M) (j : Fin c),
        let s : ℕ := b.val * c + j.val
        let R : ℝ := 1 / 2 + ((s : ℝ) + 1) / (2 * ((M * c : ℕ) : ℝ))
        ∀ u ∈ centers m (colEquiv j), ∀ z ∈ Cap u R (6 / (m : ℝ)),
          2 ≤ ‖MvPolynomial.eval z P‖) := by
  let T : ℕ := M * c
  set ρ : ℝ := 6 / (m : ℝ)
  set Δ : ℝ := 1 / (2 * (T : ℝ))
  have hT_pos : 0 < T := Nat.mul_pos hM_pos hc_pos
  have hT_real : (0 : ℝ) < (T : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hρ_pos : 0 < ρ := by positivity
  let R : ℕ → ℝ := fun s => 1 / 2 + ((s : ℝ) + 1) / (2 * (T : ℝ))
  let layerCenters : ℕ → Finset (Fin 3 → ℂ) := fun s =>
    centers m (colEquiv ⟨s % c, Nat.mod_lt s hc_pos⟩)
  -- Inductive construction for n ≤ T
  have hind : ∀ n : ℕ, n ≤ T → ∃ P : MvPolynomial (Fin 3) ℂ,
      (∀ z : Fin 3 → ℂ, hermNorm z ≤ 1 / 4 →
        ‖MvPolynomial.eval z P - z 0‖ ≤ ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 5)) ∧
      (∀ s < n, ∀ u ∈ layerCenters s, ∀ z ∈ Cap u (R s) ρ,
        3 - ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 5) ≤ ‖MvPolynomial.eval z P‖) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨MvPolynomial.X 0, ?_, ?_⟩
      · intro z _; simp
      · intro s hs; omega
    | succ n ih =>
      intro hn
      obtain ⟨Pn, hPn_ball, hPn_caps⟩ := ih (Nat.le_of_succ_le hn)
      have hball_compact : IsCompact {z : Fin 3 → ℂ | hermNorm z ≤ 1} := by
        have hsub : {z : Fin 3 → ℂ | hermNorm z ≤ 1} ⊆ Metric.closedBall (0 : Fin 3 → ℂ) 1 := by
          intro z hz
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          intro i
          exact le_trans (hermNorm_coord_le z i) hz
        have hclosed : IsClosed {z : Fin 3 → ℂ | hermNorm z ≤ 1} :=
          isClosed_le continuous_hermNorm continuous_const
        exact (isCompact_closedBall (0 : Fin 3 → ℂ) 1).of_isClosed_subset hclosed hsub
      have hPn_cont : Continuous (fun z : Fin 3 → ℂ => MvPolynomial.eval z Pn) :=
        mvPolynomial_continuous Pn
      obtain ⟨B_n, hB_n⟩ := hball_compact.exists_bound_of_continuousOn hPn_cont.continuousOn
      set M_n : ℝ := max B_n 0
      have hMn_nn : 0 ≤ M_n := le_max_right _ _
      have hRn_pos : 0 < R n := by
        dsimp [R]
        have hpos : 0 < ((n : ℝ) + 1) / (2 * (T : ℝ)) := by positivity
        linarith
      have hRn_le : R n ≤ 1 := by
        dsimp [R]
        have hn1 : ((n : ℝ) + 1) ≤ (T : ℝ) := by exact_mod_cast hn
        have : ((n : ℝ) + 1) / (2 * (T : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hgap_n : R n * ρ ^ 2 ≤ Δ := by
        calc R n * ρ ^ 2 ≤ 1 * ρ ^ 2 := mul_le_mul_of_nonneg_right hRn_le (sq_nonneg _)
          _ = ρ ^ 2 := one_mul _
          _ ≤ Δ := hρ_sq
      have hsep_n : ∀ u ∈ layerCenters n, ∀ u' ∈ layerCenters n, u ≠ u' → 5 * ρ ≤ hermNorm (u - u') := by
        intro u hu u' hu' hne
        have := centers_separated hm _ hu hu' hne
        have h30 : 30 / (m : ℝ) = 5 * ρ := by dsimp [ρ]; ring
        linarith
      obtain ⟨Qn, hQn_small, hQn_big⟩ := exists_layer_poly (layerCenters n) (R n) ρ Δ
        (M_n + 3) ((1 / 2 : ℝ) ^ (n + 5)) hRn_pos hRn_le hρ_pos hgap_n
        (by positivity) (by linarith)
        (fun u hu => centers_unit hm _ hu) hsep_n
      refine ⟨Pn + Qn, ?_, ?_⟩
      · intro z hz
        have hz_in : hermNorm z ≤ R n - Δ := by
          dsimp [R, Δ]
          have hnn : 0 ≤ (n : ℝ) / (2 * (T : ℝ)) := by positivity
          have heq : ((n : ℝ) + 1) / (2 * (T : ℝ)) - 1 / (2 * (T : ℝ)) = (n : ℝ) / (2 * (T : ℝ)) := by ring
          linarith
        rw [map_add, Finset.sum_range_succ]
        have htri : ‖MvPolynomial.eval z Pn + MvPolynomial.eval z Qn - z 0‖ ≤
            ‖MvPolynomial.eval z Pn - z 0‖ + ‖MvPolynomial.eval z Qn‖ := by
          have : MvPolynomial.eval z Pn + MvPolynomial.eval z Qn - z 0 =
              (MvPolynomial.eval z Pn - z 0) + MvPolynomial.eval z Qn := by ring
          rw [this]
          exact norm_add_le _ _
        linarith [hPn_ball z hz, hQn_small z hz_in]
      · intro s hs u hu z hz
        rw [map_add, Finset.sum_range_succ]
        by_cases hsn : s < n
        · have hz_in : hermNorm z ≤ R n - Δ := by
            rw [hz.1]
            dsimp [R, Δ]
            have hle : ((s : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hsn
            have : ((s : ℝ) + 1) / (2 * (T : ℝ)) ≤ ((n : ℝ) + 1) / (2 * (T : ℝ)) - 1 / (2 * (T : ℝ)) := by
              rw [← sub_div]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
            linarith
          have htri := norm_sub_norm_le (MvPolynomial.eval z Pn) (-MvPolynomial.eval z Qn)
          rw [sub_neg_eq_add, norm_neg] at htri
          linarith [hPn_caps s hsn u hu z hz, hQn_small z hz_in]
        · have hseq : s = n := by omega
          subst hseq
          have hz1 : hermNorm z ≤ 1 := by rw [hz.1]; exact hRn_le
          have hPn_le : ‖MvPolynomial.eval z Pn‖ ≤ M_n :=
            le_trans (hB_n z hz1) (le_max_left _ _)
          have htri := norm_sub_norm_le (MvPolynomial.eval z Qn) (-MvPolynomial.eval z Pn)
          rw [sub_neg_eq_add, add_comm, norm_neg] at htri
          have hsum_nn : 0 ≤ (∑ k ∈ Finset.range s, (1 / 2 : ℝ) ^ (k + 5)) + (1 / 2 : ℝ) ^ (s + 5) :=
            add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          linarith [hQn_big u hu z hz]
  obtain ⟨P, hP_ball, hP_caps⟩ := hind T le_rfl
  have hgeom : (∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ (k + 5)) ≤ 1 / 16 := by
    have hfactor : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 5) = (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ k := fun k => by
      rw [pow_add]; norm_num; ring
    simp_rw [hfactor, ← Finset.mul_sum]
    have hgs : ∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ T := by positivity
      have heq : ((1 / 2 : ℝ) ^ T - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ T) := by ring
      linarith
    linarith
  refine ⟨P, fun z hz => le_trans (hP_ball z hz) hgeom, ?_⟩
  intro b j
  dsimp only
  intro u hu z hz
  have hs_lt : b.val * c + j.val < T := by
    dsimp [T]
    have h1 : b.val * c + j.val < b.val * c + c :=
      Nat.add_lt_add_left j.isLt _
    have h2 : (b.val + 1) * c ≤ M * c := Nat.mul_le_mul_right c b.isLt
    linarith
  have hmod : (b.val * c + j.val) % c = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hu' : u ∈ layerCenters (b.val * c + j.val) := by
    dsimp [layerCenters]
    have hfin : (⟨(b.val * c + j.val) % c, Nat.mod_lt _ hc_pos⟩ : Fin c) = j :=
      Fin.ext hmod
    rw [hfin]
    exact hu
  have hcap_ge := hP_caps (b.val * c + j.val) hs_lt u hu' z hz
  linarith

end TaylorLabyrinthPoly

/-! ### Module 5: Non-surjectivity of polynomial maps `ℂ³ → ℂ⁴` and Minimum Modulus Root -/

section PolyMapAndRoot

open Classical

lemma mvPolynomial_lipschitzOn_box (P : MvPolynomial (Fin 3) ℂ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ w : Fin 3 → ℂ, ‖w‖ ≤ R → ‖MvPolynomial.eval w P‖ ≤ M) ∧
      (∀ x y : Fin 3 → ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖MvPolynomial.eval x P - MvPolynomial.eval y P‖ ≤ L * ‖x - y‖) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖, norm_nonneg _, 0, le_rfl, ?_, ?_⟩
    · intro w _; simp
    · intro x y _ _; simp
  | add p q ihp ihq =>
    obtain ⟨Mp, hMp, Lp, hLp, hp_bdd, hp_lip⟩ := ihp
    obtain ⟨Mq, hMq, Lq, hLq, hq_bdd, hq_lip⟩ := ihq
    refine ⟨Mp + Mq, add_nonneg hMp hMq, Lp + Lq, add_nonneg hLp hLq, ?_, ?_⟩
    · intro w hw
      rw [map_add]
      exact le_trans (norm_add_le _ _) (add_le_add (hp_bdd w hw) (hq_bdd w hw))
    · intro x y hx hy
      rw [map_add, map_add]
      have hre : MvPolynomial.eval x p + MvPolynomial.eval x q -
          (MvPolynomial.eval y p + MvPolynomial.eval y q) =
          (MvPolynomial.eval x p - MvPolynomial.eval y p) +
          (MvPolynomial.eval x q - MvPolynomial.eval y q) := by ring
      rw [hre]
      calc ‖(MvPolynomial.eval x p - MvPolynomial.eval y p) +
              (MvPolynomial.eval x q - MvPolynomial.eval y q)‖
          ≤ ‖MvPolynomial.eval x p - MvPolynomial.eval y p‖ +
            ‖MvPolynomial.eval x q - MvPolynomial.eval y q‖ := norm_add_le _ _
        _ ≤ Lp * ‖x - y‖ + Lq * ‖x - y‖ := add_le_add (hp_lip x y hx hy) (hq_lip x y hx hy)
        _ = (Lp + Lq) * ‖x - y‖ := by ring
  | mul_X p i ihp =>
    obtain ⟨Mp, hMp, Lp, hLp, hp_bdd, hp_lip⟩ := ihp
    refine ⟨Mp * R, mul_nonneg hMp hR, Lp * R + Mp, add_nonneg (mul_nonneg hLp hR) hMp, ?_, ?_⟩
    · intro w hw
      rw [map_mul, MvPolynomial.eval_X, norm_mul]
      exact mul_le_mul (hp_bdd w hw) (le_trans (norm_le_pi_norm w i) hw) (norm_nonneg _) hMp
    · intro x y hx hy
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
      have hre : MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
          (MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
          MvPolynomial.eval y p * (x i - y i) := by ring
      rw [hre]
      have hxi : ‖x i‖ ≤ R := le_trans (norm_le_pi_norm x i) hx
      have hxyi : ‖x i - y i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
      calc ‖(MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
              MvPolynomial.eval y p * (x i - y i)‖
          ≤ ‖(MvPolynomial.eval x p - MvPolynomial.eval y p) * x i‖ +
            ‖MvPolynomial.eval y p * (x i - y i)‖ := norm_add_le _ _
        _ = ‖MvPolynomial.eval x p - MvPolynomial.eval y p‖ * ‖x i‖ +
            ‖MvPolynomial.eval y p‖ * ‖x i - y i‖ := by rw [norm_mul, norm_mul]
        _ ≤ (Lp * ‖x - y‖) * R + Mp * ‖x - y‖ :=
            add_le_add
              (mul_le_mul (hp_lip x y hx hy) hxi (norm_nonneg _) (mul_nonneg hLp (norm_nonneg _)))
              (mul_le_mul (hp_bdd y hy) hxyi (norm_nonneg _) hMp)
        _ = (Lp * R + Mp) * ‖x - y‖ := by ring

lemma exists_not_mem_range_poly_map (q : Fin 4 → MvPolynomial (Fin 3) ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ a : Fin 4 → ℂ, (∀ i : Fin 4, ‖a i‖ < r) ∧
      a ∉ Set.range (fun w : Fin 3 → ℂ => fun i : Fin 4 => MvPolynomial.eval w (q i)) := by
  let Φ : (Fin 3 → ℂ) → (Fin 4 → ℂ) := fun w i => MvPolynomial.eval w (q i)
  have hΦ_cont : Continuous Φ := continuous_pi fun i => mvPolynomial_continuous (q i)
  let B : ℕ → Set (Fin 3 → ℂ) := fun m => Metric.closedBall (0 : Fin 3 → ℂ) (m : ℝ)
  have hclosed_dense : ∀ m : ℕ, IsOpen (Φ '' B m)ᶜ ∧ Dense (Φ '' B m)ᶜ := by
    intro m
    have hcomp : IsCompact (Φ '' B m) := (isCompact_closedBall (0 : Fin 3 → ℂ) (m : ℝ)).image hΦ_cont
    refine ⟨hcomp.isClosed.isOpen_compl, ?_⟩
    rw [dense_iff_closure_eq, closure_compl, ← Set.compl_empty, compl_inj_iff]
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ha_int
    obtain ⟨δ, hδ_pos, hball⟩ := ha_int
    -- Obtain uniform Lipschitz constant L ≥ 1 on B m
    have hlip_each : ∀ i : Fin 4, ∃ L ≥ 0, ∀ x y : Fin 3 → ℂ, ‖x‖ ≤ (m : ℝ) → ‖y‖ ≤ (m : ℝ) →
        ‖MvPolynomial.eval x (q i) - MvPolynomial.eval y (q i)‖ ≤ L * ‖x - y‖ := by
      intro i
      obtain ⟨_, _, L, hL, _, hlip⟩ := mvPolynomial_lipschitzOn_box (q i) (m : ℝ) (Nat.cast_nonneg m)
      exact ⟨L, hL, hlip⟩
    choose Li hLi_nn hLi using hlip_each
    set L : ℝ := max 1 (∑ i : Fin 4, Li i)
    have hL_ge1 : 1 ≤ L := le_max_left _ _
    have hL_pos : 0 < L := by linarith
    have hΦ_lip : ∀ x ∈ B m, ∀ y ∈ B m, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖ := by
      intro x hx y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_pos.le (norm_nonneg _))]
      intro i
      have hLi_le : Li i ≤ L :=
        le_trans (Finset.single_le_sum (f := Li) (fun j _ => hLi_nn j) (Finset.mem_univ i)) (le_max_right _ _)
      calc ‖(Φ x - Φ y) i‖ = ‖MvPolynomial.eval x (q i) - MvPolynomial.eval y (q i)‖ := rfl
        _ ≤ Li i * ‖x - y‖ := hLi i x y hx hy
        _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hLi_le (norm_nonneg _)
    set s : ℝ := 2 * (m : ℝ) + 1
    have hs_pos : 0 < s := by positivity
    set C : ℝ := 16 * L * s / δ
    have hC_pos : 0 < C := by positivity
    set K : ℕ := Nat.ceil ((C + 2) ^ 3) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hK_gt : (C + 2) ^ 3 < (K : ℝ) := by
      have h1 : (C + 2) ^ 3 ≤ (Nat.ceil ((C + 2) ^ 3) : ℝ) := Nat.le_ceil _
      have h2 : (K : ℝ) = (Nat.ceil ((C + 2) ^ 3) : ℝ) + 1 := by simp [K]
      linarith
    set N : ℕ := Nat.ceil (C * (K : ℝ)) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_ge : C * (K : ℝ) ≤ (N : ℝ) := by
      have h1 : C * (K : ℝ) ≤ (Nat.ceil (C * (K : ℝ)) : ℝ) := Nat.le_ceil _
      have h2 : (N : ℝ) = (Nat.ceil (C * (K : ℝ)) : ℝ) + 1 := by simp [N]
      linarith
    have hN_le : (N : ℝ) ≤ (C + 2) * (K : ℝ) := by
      have h1 : (Nat.ceil (C * (K : ℝ)) : ℝ) < C * (K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (N : ℝ) = (Nat.ceil (C * (K : ℝ)) : ℝ) + 1 := by simp [N]
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      nlinarith
    -- Define K^8 grid points inside Metric.ball a δ
    let step : ℝ := δ / (4 * (K : ℝ))
    have hstep_pos : 0 < step := by positivity
    let grid : (Fin 8 → Fin K) → (Fin 4 → ℂ) := fun g j =>
      a j + ⟨((g ⟨2 * j.val, by omega⟩).val : ℝ) * step,
             ((g ⟨2 * j.val + 1, by omega⟩).val : ℝ) * step⟩
    have hgrid_mem : ∀ g, grid g ∈ Φ '' B m := by
      intro g
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ_pos]
      intro j
      change ‖a j + ⟨((g ⟨2 * j.val, by omega⟩).val : ℝ) * step,
        ((g ⟨2 * j.val + 1, by omega⟩).val : ℝ) * step⟩ - a j‖ < δ
      rw [add_sub_cancel_left]
      have htri := Complex.norm_le_abs_re_add_abs_im
        (⟨((g ⟨2 * j.val, by omega⟩).val : ℝ) * step,
          ((g ⟨2 * j.val + 1, by omega⟩).val : ℝ) * step⟩ : ℂ)
      have h1 : ((g ⟨2 * j.val, by omega⟩).val : ℝ) < (K : ℝ) := by exact_mod_cast (g _).isLt
      have h2 : ((g ⟨2 * j.val + 1, by omega⟩).val : ℝ) < (K : ℝ) := by exact_mod_cast (g _).isLt
      have hre : |((g ⟨2 * j.val, by omega⟩).val : ℝ) * step| < δ / 4 := by
        rw [abs_of_nonneg (by positivity)]
        dsimp [step]
        have : ((g ⟨2 * j.val, by omega⟩).val : ℝ) * (δ / (4 * (K : ℝ))) < (K : ℝ) * (δ / (4 * (K : ℝ))) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
        have hcancel : (K : ℝ) * (δ / (4 * (K : ℝ))) = δ / 4 := by field_simp [hK_real_pos.ne']
        linarith
      have him : |((g ⟨2 * j.val + 1, by omega⟩).val : ℝ) * step| < δ / 4 := by
        rw [abs_of_nonneg (by positivity)]
        dsimp [step]
        have : ((g ⟨2 * j.val + 1, by omega⟩).val : ℝ) * (δ / (4 * (K : ℝ))) < (K : ℝ) * (δ / (4 * (K : ℝ))) :=
          mul_lt_mul_of_pos_right h2 (by positivity)
        have hcancel : (K : ℝ) * (δ / (4 * (K : ℝ))) = δ / 4 := by field_simp [hK_real_pos.ne']
        linarith
      linarith
    have hgrid_sep : ∀ g g', g ≠ g' → step ≤ ‖grid g - grid g'‖ := by
      intro g g' hne
      have ⟨idx, hidx⟩ : ∃ idx : Fin 8, g idx ≠ g' idx := by
        by_contra h; push Not at h; exact hne (funext h)
      have hdiff1 : (1 : ℝ) ≤ |((g idx).val : ℝ) - ((g' idx).val : ℝ)| := by
        have hval_ne : (g idx).val ≠ (g' idx).val := fun h => hidx (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
        · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (by exact_mod_cast hlt))]
          have : (g idx).val + 1 ≤ (g' idx).val := hlt
          have : ((g idx).val : ℝ) + 1 ≤ ((g' idx).val : ℝ) := by exact_mod_cast this
          linarith
        · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hgt))]
          have : (g' idx).val + 1 ≤ (g idx).val := hgt
          have : ((g' idx).val : ℝ) + 1 ≤ ((g idx).val : ℝ) := by exact_mod_cast this
          linarith
      let j : Fin 4 := ⟨idx.val / 2, by omega⟩
      have hle_pi : ‖(grid g - grid g') j‖ ≤ ‖grid g - grid g'‖ := norm_le_pi_norm (grid g - grid g') j
      by_cases heven : idx.val % 2 = 0
      · have hidx_eq : (⟨2 * j.val, by omega⟩ : Fin 8) = idx := Fin.ext (by dsimp [j]; omega)
        have hre_eq : ((grid g - grid g') j).re =
            (((g idx).val : ℝ) - ((g' idx).val : ℝ)) * step := by
          change (grid g j - grid g' j).re = _
          simp only [grid, add_sub_add_left_eq_sub, Complex.sub_re, hidx_eq]
          ring
        have hre_le : |((grid g - grid g') j).re| ≤ ‖(grid g - grid g') j‖ := Complex.abs_re_le_norm _
        rw [hre_eq, abs_mul, abs_of_pos hstep_pos] at hre_le
        have : step ≤ |((g idx).val : ℝ) - ((g' idx).val : ℝ)| * step := by nlinarith
        linarith
      · have hidx_eq : (⟨2 * j.val + 1, by omega⟩ : Fin 8) = idx := Fin.ext (by dsimp [j]; omega)
        have him_eq : ((grid g - grid g') j).im =
            (((g idx).val : ℝ) - ((g' idx).val : ℝ)) * step := by
          change (grid g j - grid g' j).im = _
          simp only [grid, add_sub_add_left_eq_sub, Complex.sub_im, hidx_eq]
          ring
        have him_le : |((grid g - grid g') j).im| ≤ ‖(grid g - grid g') j‖ := Complex.abs_im_le_norm _
        rw [him_eq, abs_mul, abs_of_pos hstep_pos] at him_le
        have : step ≤ |((g idx).val : ℝ) - ((g' idx).val : ℝ)| * step := by nlinarith
        linarith
    choose pre hpre_mem hpre_eq using hgrid_mem
    -- Map B m into N^6 cells
    let cell : (Fin 3 → ℂ) → (Fin 6 → Fin N) := fun w k =>
      ⟨min (N - 1) (Nat.floor (((toR6 w k + (m : ℝ)) / s) * (N : ℝ))), by omega⟩
    have hcell_diam : ∀ w ∈ B m, ∀ w' ∈ B m, cell w = cell w' →
        ‖w - w'‖ ≤ 2 * s / (N : ℝ) := by
      intro w hw w' hw' hceq
      rw [Metric.mem_closedBall, dist_zero_right] at hw hw'
      have hcoord : ∀ k : Fin 6, |toR6 w k - toR6 w' k| ≤ s / (N : ℝ) := by
        intro k
        have hbd : ∀ z : Fin 3 → ℂ, ‖z‖ ≤ (m : ℝ) →
            0 ≤ ((toR6 z k + (m : ℝ)) / s) * (N : ℝ) ∧
            ((toR6 z k + (m : ℝ)) / s) * (N : ℝ) < (N : ℝ) := by
          intro z hz
          have hzk : |toR6 z k| ≤ (m : ℝ) := by
            have hk_abs : |toR6 z k| ≤ ‖z ⟨k.val / 2, by omega⟩‖ := by
              fin_cases k
              · exact Complex.abs_re_le_norm (z 0)
              · exact Complex.abs_im_le_norm (z 0)
              · exact Complex.abs_re_le_norm (z 1)
              · exact Complex.abs_im_le_norm (z 1)
              · exact Complex.abs_re_le_norm (z 2)
              · exact Complex.abs_im_le_norm (z 2)
            exact le_trans hk_abs (le_trans (norm_le_pi_norm z _) hz)
          have hlo : 0 ≤ toR6 z k + (m : ℝ) := by linarith [(abs_le.mp hzk).1]
          have hhi : toR6 z k + (m : ℝ) < s := by dsimp [s]; linarith [(abs_le.mp hzk).2]
          refine ⟨by positivity, ?_⟩
          have hlt1 : (toR6 z k + (m : ℝ)) / s < 1 := (div_lt_one hs_pos).mpr hhi
          nlinarith
        obtain ⟨hw0, hwN⟩ := hbd w hw
        obtain ⟨hw'0, hw'N⟩ := hbd w' hw'
        have hfl_lt : Nat.floor (((toR6 w k + (m : ℝ)) / s) * (N : ℝ)) < N :=
          (Nat.floor_lt hw0).mpr hwN
        have hfl'_lt : Nat.floor (((toR6 w' k + (m : ℝ)) / s) * (N : ℝ)) < N :=
          (Nat.floor_lt hw'0).mpr hw'N
        have hck : (cell w k).val = (cell w' k).val := by rw [hceq]
        dsimp [cell] at hck
        rw [min_eq_right (by omega), min_eq_right (by omega)] at hck
        set fl := Nat.floor (((toR6 w k + (m : ℝ)) / s) * (N : ℝ))
        have h1lo : (fl : ℝ) ≤ ((toR6 w k + (m : ℝ)) / s) * (N : ℝ) := Nat.floor_le hw0
        have h1hi : ((toR6 w k + (m : ℝ)) / s) * (N : ℝ) < (fl : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2lo : (fl : ℝ) ≤ ((toR6 w' k + (m : ℝ)) / s) * (N : ℝ) := by rw [hck]; exact Nat.floor_le hw'0
        have h2hi : ((toR6 w' k + (m : ℝ)) / s) * (N : ℝ) < (fl : ℝ) + 1 := by rw [hck]; exact Nat.lt_floor_add_one _
        have hdiff_le : |((toR6 w k + (m : ℝ)) / s) * (N : ℝ) - ((toR6 w' k + (m : ℝ)) / s) * (N : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        have hfact : ((toR6 w k + (m : ℝ)) / s) * (N : ℝ) - ((toR6 w' k + (m : ℝ)) / s) * (N : ℝ) =
            (toR6 w k - toR6 w' k) * ((N : ℝ) / s) := by ring
        rw [hfact, abs_mul, abs_of_pos (div_pos hN_real_pos hs_pos)] at hdiff_le
        rw [le_div_iff₀ hN_real_pos]
        rw [mul_div_assoc', div_le_iff₀ hs_pos, one_mul] at hdiff_le
        linarith
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      have h2s : s / (N : ℝ) + s / (N : ℝ) = 2 * s / (N : ℝ) := by ring
      intro i
      fin_cases i
      · have h0 := hcoord 0; have h1 := hcoord 1
        have htri := Complex.norm_le_abs_re_add_abs_im (w 0 - w' 0)
        change |(w 0).re - (w' 0).re| ≤ s / (N : ℝ) at h0
        change |(w 0).im - (w' 0).im| ≤ s / (N : ℝ) at h1
        change ‖w 0 - w' 0‖ ≤ 2 * s / (N : ℝ)
        rw [Complex.sub_re, Complex.sub_im] at htri
        linarith
      · have h2 := hcoord 2; have h3 := hcoord 3
        have htri := Complex.norm_le_abs_re_add_abs_im (w 1 - w' 1)
        change |(w 1).re - (w' 1).re| ≤ s / (N : ℝ) at h2
        change |(w 1).im - (w' 1).im| ≤ s / (N : ℝ) at h3
        change ‖w 1 - w' 1‖ ≤ 2 * s / (N : ℝ)
        rw [Complex.sub_re, Complex.sub_im] at htri
        linarith
      · have h4 := hcoord 4; have h5 := hcoord 5
        have htri := Complex.norm_le_abs_re_add_abs_im (w 2 - w' 2)
        change |(w 2).re - (w' 2).re| ≤ s / (N : ℝ) at h4
        change |(w 2).im - (w' 2).im| ≤ s / (N : ℝ) at h5
        change ‖w 2 - w' 2‖ ≤ 2 * s / (N : ℝ)
        rw [Complex.sub_re, Complex.sub_im] at htri
        linarith
    -- Injectivity of g ↦ cell (pre g)
    have hinj : Function.Injective (fun g : Fin 8 → Fin K => cell (pre g)) := by
      intro g g' hceq
      by_contra hne
      have hsep := hgrid_sep g g' hne
      have hdiam := hcell_diam (pre g) (hpre_mem g) (pre g') (hpre_mem g') hceq
      have hlip := hΦ_lip (pre g) (hpre_mem g) (pre g') (hpre_mem g')
      rw [hpre_eq g, hpre_eq g'] at hlip
      have hbound : L * (2 * s / (N : ℝ)) < step := by
        dsimp [step]
        have h1 : 2 * L * s / (N : ℝ) ≤ 2 * L * s / (C * (K : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hN_ge
        have h2 : 2 * L * s / (C * (K : ℝ)) = δ / (8 * (K : ℝ)) := by
          dsimp [C]; field_simp [hL_pos.ne', hs_pos.ne', hδ_pos.ne', hK_real_pos.ne']; ring
        have h3 : L * (2 * s / (N : ℝ)) = 2 * L * s / (N : ℝ) := by ring
        have h4 : δ / (8 * (K : ℝ)) < δ / (4 * (K : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have hmid : L * ‖pre g - pre g'‖ ≤ L * (2 * s / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiam hL_pos.le
      linarith
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fun, Fintype.card_fin] at hcard
    have hcard_real : ((K : ℝ) ^ 8) ≤ ((N : ℝ) ^ 6) := by exact_mod_cast hcard
    have hN6 : (N : ℝ) ^ 6 ≤ ((C + 2) * (K : ℝ)) ^ 6 :=
      pow_le_pow_left₀ hN_real_pos.le hN_le 6
    have hpow_gt : (C + 2) ^ 6 < (K : ℝ) ^ 2 := by
      have hsq : ((C + 2) ^ 3) ^ 2 < (K : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hK_gt (by positivity) (by norm_num)
      have heq : ((C + 2) ^ 3) ^ 2 = (C + 2) ^ 6 := by ring
      linarith
    have hK8_gt : ((C + 2) * (K : ℝ)) ^ 6 < (K : ℝ) ^ 8 := by
      rw [mul_pow]
      have hK6_pos : (0 : ℝ) < (K : ℝ) ^ 6 := by positivity
      have hmul : (C + 2) ^ 6 * (K : ℝ) ^ 6 < (K : ℝ) ^ 2 * (K : ℝ) ^ 6 :=
        mul_lt_mul_of_pos_right hpow_gt hK6_pos
      have heq : (K : ℝ) ^ 2 * (K : ℝ) ^ 6 = (K : ℝ) ^ 8 := by ring
      linarith
    linarith
  -- Apply Baire category theorem in Fin 4 → ℂ
  have hdense : Dense (⋂ m : ℕ, (Φ '' B m)ᶜ) :=
    dense_iInter_of_isOpen_nat (fun m => (hclosed_dense m).1) (fun m => (hclosed_dense m).2)
  have hball_ne : (Metric.ball (0 : Fin 4 → ℂ) r).Nonempty := ⟨0, Metric.mem_ball_self hr⟩
  obtain ⟨a, ha_ball, ha_inter⟩ := hdense.inter_open_nonempty _ Metric.isOpen_ball hball_ne
  refine ⟨a, ?_, ?_⟩
  · intro i
    rw [Metric.mem_ball, dist_zero_right] at ha_ball
    exact lt_of_le_of_lt (norm_le_pi_norm a i) ha_ball
  · rintro ⟨w, rfl⟩
    let m : ℕ := Nat.ceil ‖w‖
    have hw_mem : w ∈ B m := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Nat.le_ceil ‖w‖
    have ha_compl : Φ w ∈ (Φ '' B m)ᶜ := Set.mem_iInter.mp ha_inter m
    exact ha_compl ⟨w, hw_mem, rfl⟩

lemma exists_root_in_ball_of_poly (g : Polynomial ℂ)
    (h0 : ‖g.eval 0‖ < 1 / 10)
    (hbd : ∀ w : ℂ, ‖w‖ = 1 / 4 → 1 / 10 < ‖g.eval w‖) :
    ∃ w : ℂ, ‖w‖ < 1 / 4 ∧ g.eval w = 0 := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (1 / 4)) := isCompact_closedBall 0 (1 / 4)
  have hne : (Metric.closedBall (0 : ℂ) (1 / 4)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hg_cont : Continuous (fun w : ℂ => g.eval w) := by
    have heq : (fun w : ℂ => g.eval w) = fun w => ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * w ^ j := by
      ext w; exact Polynomial.eval_eq_sum_range w
    rw [heq]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_id.pow j)
  have hcont : ContinuousOn (fun w : ℂ => ‖g.eval w‖) (Metric.closedBall 0 (1 / 4)) :=
    hg_cont.norm.continuousOn
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hcomp.exists_isMinOn hne hcont
  rw [Metric.mem_closedBall, dist_zero_right] at hw₀_mem
  have hmin_le : ‖g.eval w₀‖ ≤ ‖g.eval 0‖ :=
    hw₀_min (Metric.mem_closedBall_self (by norm_num))
  have hw₀_lt : ‖w₀‖ < 1 / 4 := by
    apply lt_of_le_of_ne hw₀_mem
    intro heq
    have := hbd w₀ heq
    linarith
  refine ⟨w₀, hw₀_lt, ?_⟩
  by_contra hgw0
  -- Shift to h(t) = g(t + w₀) / g(w₀)
  let h : Polynomial ℂ := (g.comp (Polynomial.X + Polynomial.C w₀)) * Polynomial.C ((g.eval w₀)⁻¹)
  have hh_eval : ∀ t : ℂ, h.eval t = g.eval (t + w₀) / g.eval w₀ := by
    intro t
    simp [h, Polynomial.eval_mul, Polynomial.eval_comp, div_eq_mul_inv]
  have hh0 : h.eval 0 = 1 := by rw [hh_eval, zero_add, div_self hgw0]
  have hh1_ne : h - 1 ≠ 0 := by
    intro hzero
    have heq : h = 1 := sub_eq_zero.mp hzero
    have hval := hh_eval ((1 / 4 : ℂ) - w₀)
    rw [heq, Polynomial.eval_one, sub_add_cancel] at hval
    have h14_norm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have hbig := hbd (1 / 4 : ℂ) h14_norm
    have hnorm1 : ‖(1 : ℂ)‖ = ‖g.eval (1 / 4 : ℂ) / g.eval w₀‖ := congrArg norm hval
    rw [norm_one, norm_div] at hnorm1
    have hgpos : 0 < ‖g.eval w₀‖ := norm_pos_iff.mpr hgw0
    rw [eq_div_iff hgpos.ne'] at hnorm1
    linarith
  set k : ℕ := (h - 1).natTrailingDegree
  have hck_ne : (h - 1).coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hh1_ne
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hck_ne
    apply hck_ne
    have h0c : h.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, hh0]
    rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, h0c, sub_self]
  set c : ℂ := (h - 1).coeff k
  have hc_norm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hck_ne
  -- Unit vector u with c * u ^ k = -‖c‖
  let u : ℂ := Complex.exp (Complex.I * (((Real.pi - Complex.arg c) / (k : ℝ) : ℝ) : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hcu_pow : c * u ^ k = -((‖c‖ : ℝ) : ℂ) := by
    dsimp [u]
    rw [← Complex.exp_nat_mul]
    have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hexp_arg : (k : ℂ) * (Complex.I * (((Real.pi - Complex.arg c) / (k : ℝ) : ℝ) : ℂ)) =
        Complex.I * (Real.pi : ℂ) - Complex.I * (Complex.arg c : ℂ) := by
      push_cast; field_simp [hk_ne]
    rw [hexp_arg, Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I,
      mul_comm Complex.I (Complex.arg c : ℂ)]
    have hc_polar := Complex.norm_mul_exp_arg_mul_I c
    have hexp_ne : Complex.exp ((Complex.arg c : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    calc c * (-1 / Complex.exp ((Complex.arg c : ℂ) * Complex.I))
        = (‖c‖ * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) *
            (-1 / Complex.exp ((Complex.arg c : ℂ) * Complex.I)) := by rw [hc_polar]
      _ = -((‖c‖ : ℝ) : ℂ) := by field_simp [hexp_ne]
  -- Bound higher terms of (h - 1)
  set D : ℕ := (h - 1).natDegree
  have hk_le_D : k ≤ D := Polynomial.natTrailingDegree_le_natDegree (h - 1)
  set M : ℝ := ∑ j ∈ Finset.range (D + 1), ‖(h - 1).coeff j‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set s : ℝ := min ((1 / 4 - ‖w₀‖) / 2) (min (1 / 2) (min (‖c‖ / (2 * (M + 1))) (1 / (2 * (‖c‖ + 1)))))
  have hs_pos : 0 < s := by
    refine lt_min (by linarith) (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hs_le_half : s ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hs_le_ball : s ≤ (1 / 4 - ‖w₀‖) / 2 := min_le_left _ _
  have hs_le_M : s ≤ ‖c‖ / (2 * (M + 1)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hs_le_c : s ≤ 1 / (2 * (‖c‖ + 1)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let t : ℂ := ((s : ℝ) : ℂ) * u
  have ht_norm : ‖t‖ = s := by
    dsimp [t]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hu_norm, mul_one]
  -- Evaluate h at t
  have hdecomp : h.eval t = ((1 - ‖c‖ * s ^ k : ℝ) : ℂ) +
      ∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (h - 1).coeff j * t ^ j := by
    have he1 : h.eval t = 1 + (h - 1).eval t := by simp
    rw [he1, Polynomial.eval_eq_sum_range (p := h - 1)]
    have hk_mem : k ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_D)
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have hrest_eq : ∑ j ∈ (Finset.range (D + 1)).erase k, (h - 1).coeff j * t ^ j =
        ∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (h - 1).coeff j * t ^ j := by
      symm
      apply Finset.sum_subset
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_erase.mpr ⟨by omega, hj.1⟩
      · intro j hj hnot
        rw [Finset.mem_erase] at hj
        rw [Finset.mem_filter] at hnot
        have hnot_gt : ¬ (k < j) := fun hgt => hnot ⟨hj.2, hgt⟩
        have hlt : j < k := by omega
        have hcz : (h - 1).coeff j = 0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt
        rw [hcz, zero_mul]
    rw [hrest_eq]
    have hterm_k : c * t ^ k = -(((‖c‖ * s ^ k : ℝ) : ℂ)) := by
      dsimp [t]
      rw [mul_pow, ← mul_assoc, mul_comm c, mul_assoc, hcu_pow]
      push_cast; ring
    change 1 + (c * t ^ k + _) = _
    rw [hterm_k]
    push_cast; ring
  have h1_sub_pos : 0 ≤ 1 - ‖c‖ * s ^ k := by
    have hsk_le : s ^ k ≤ s := by
      calc s ^ k ≤ s ^ 1 := pow_le_pow_of_le_one hs_pos.le (by linarith) hk_pos
        _ = s := pow_one s
    have hcs : ‖c‖ * s ≤ 1 / 2 := by
      have : ‖c‖ * s ≤ ‖c‖ * (1 / (2 * (‖c‖ + 1))) := mul_le_mul_of_nonneg_left hs_le_c hc_norm_pos.le
      have h2 : ‖c‖ * (1 / (2 * (‖c‖ + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    nlinarith
  have htail_le : ‖∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j),
      (h - 1).coeff j * t ^ j‖ ≤ M * s ^ (k + 1) := by
    calc ‖∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (h - 1).coeff j * t ^ j‖
        ≤ ∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), ‖(h - 1).coeff j * t ^ j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), ‖(h - 1).coeff j‖ * s ^ (k + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_filter] at hj
          rw [norm_mul, norm_pow, ht_norm]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hs_pos.le (by linarith) (by omega : k + 1 ≤ j)) (norm_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (D + 1), ‖(h - 1).coeff j‖ * s ^ (k + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (norm_nonneg _) (by positivity))
      _ = M * s ^ (k + 1) := by rw [← Finset.sum_mul]
  have hMs : M * s ^ (k + 1) ≤ (‖c‖ / 2) * s ^ k := by
    rw [pow_succ]
    have h1 : M * s ≤ ‖c‖ / 2 := by
      have h2 : M * s ≤ M * (‖c‖ / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hs_le_M hM_nn
      have h3 : M * (‖c‖ / (2 * (M + 1))) ≤ ‖c‖ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hsk_pos : 0 ≤ s ^ k := by positivity
    nlinarith
  have hh_lt1 : ‖h.eval t‖ < 1 := by
    rw [hdecomp]
    have htri := norm_add_le (((1 - ‖c‖ * s ^ k : ℝ) : ℂ))
      (∑ j ∈ (Finset.range (D + 1)).filter (fun j => k < j), (h - 1).coeff j * t ^ j)
    rw [Complex.norm_real, Real.norm_of_nonneg h1_sub_pos] at htri
    have hsk_pos : 0 < s ^ k := by positivity
    nlinarith
  have htw_mem : t + w₀ ∈ Metric.closedBall (0 : ℂ) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖t + w₀‖ ≤ ‖t‖ + ‖w₀‖ := norm_add_le _ _
      _ = s + ‖w₀‖ := by rw [ht_norm]
      _ ≤ 1 / 4 := by linarith
  have hge_min : ‖g.eval w₀‖ ≤ ‖g.eval (t + w₀)‖ := hw₀_min htw_mem
  rw [hh_eval, norm_div] at hh_lt1
  have hgpos : 0 < ‖g.eval w₀‖ := norm_pos_iff.mpr hgw0
  rw [div_lt_one hgpos] at hh_lt1
  linarith

end PolyMapAndRoot

/-! ### Module 6: Homogenization, Smoothness, and Final Disproof -/

section FinalDisproof

open Classical

noncomputable def homogExp (D : ℕ) (s : Fin 3 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin 4 =>
    if h : i.val < 3 then s ⟨i.val, h⟩ else D - s.sum (fun _ k => k)

lemma homogExp_apply_lt (D : ℕ) (s : Fin 3 →₀ ℕ) (i : Fin 3) :
    homogExp D s ⟨i.val, by omega⟩ = s i := by
  simp [homogExp, i.isLt]

lemma homogExp_apply_three (D : ℕ) (s : Fin 3 →₀ ℕ) :
    homogExp D s 3 = D - s.sum (fun _ k => k) := by
  simp [homogExp]

lemma homogExp_sum (D : ℕ) (s : Fin 3 →₀ ℕ) (hs : s.sum (fun _ k => k) ≤ D) :
    (homogExp D s).sum (fun _ k => k) = D := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
  have h0 : homogExp D s 0 = s 0 := homogExp_apply_lt D s 0
  have h1 : homogExp D s 1 = s 1 := homogExp_apply_lt D s 1
  have h2 : homogExp D s 2 = s 2 := homogExp_apply_lt D s 2
  have h3 : homogExp D s 3 = D - s.sum (fun _ k => k) := homogExp_apply_three D s
  have hsum3 : s.sum (fun _ k => k) = s 0 + s 1 + s 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
  rw [h0, h1, h2, h3]
  omega

noncomputable def homog (D : ℕ) (P : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 4) ℂ :=
  ∑ s ∈ P.support, MvPolynomial.monomial (homogExp D s) (P.coeff s)

lemma isHomogeneous_homog {D : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hD : P.totalDegree ≤ D) :
    (homog D P).IsHomogeneous D := by
  unfold homog
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  have hle : s.sum (fun _ k => k) ≤ D := le_trans (MvPolynomial.le_totalDegree hs) hD
  intro d hd
  rw [MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with heq
  · rw [← heq]
    rw [Finsupp.weight_apply]
    simpa [smul_eq_mul, one_mul] using homogExp_sum D s hle
  · exact absurd rfl hd

lemma eval_homog_lift3 (D : ℕ) (P : MvPolynomial (Fin 3) ℂ) (w : Fin 3 → ℂ) :
    MvPolynomial.eval (lift3 w) (homog D P) = MvPolynomial.eval w P := by
  unfold homog
  rw [map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_four, Fin.prod_univ_three]
  have h0 : homogExp D s 0 = s 0 := homogExp_apply_lt D s 0
  have h1 : homogExp D s 1 = s 1 := homogExp_apply_lt D s 1
  have h2 : homogExp D s 2 = s 2 := homogExp_apply_lt D s 2
  rw [h0, h1, h2, lift3_zero, lift3_one, lift3_two, lift3_three, one_pow, mul_one]

/-- Dehomogenization algebra homomorphism setting `X 3 ↦ 1`. -/
noncomputable def dehomog : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval fun i : Fin 4 =>
    if h : i.val < 3 then MvPolynomial.X ⟨i.val, h⟩ else 1

@[simp] lemma dehomog_C (c : ℂ) : dehomog (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [dehomog]
@[simp] lemma dehomog_X_0 : dehomog (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [dehomog]
@[simp] lemma dehomog_X_1 : dehomog (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [dehomog]
@[simp] lemma dehomog_X_2 : dehomog (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [dehomog]
@[simp] lemma dehomog_X_3 : dehomog (MvPolynomial.X 3) = 1 := by simp [dehomog]

lemma eval_dehomog (Q : MvPolynomial (Fin 4) ℂ) (w : Fin 3 → ℂ) :
    MvPolynomial.eval w (dehomog Q) = MvPolynomial.eval (lift3 w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [dehomog]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i
    · change MvPolynomial.eval (lift3 w) p * MvPolynomial.eval w (dehomog (MvPolynomial.X 0)) =
        MvPolynomial.eval (lift3 w) p * MvPolynomial.eval (lift3 w) (MvPolynomial.X 0)
      rw [dehomog_X_0, MvPolynomial.eval_X, MvPolynomial.eval_X, lift3_zero]
    · change MvPolynomial.eval (lift3 w) p * MvPolynomial.eval w (dehomog (MvPolynomial.X 1)) =
        MvPolynomial.eval (lift3 w) p * MvPolynomial.eval (lift3 w) (MvPolynomial.X 1)
      rw [dehomog_X_1, MvPolynomial.eval_X, MvPolynomial.eval_X, lift3_one]
    · change MvPolynomial.eval (lift3 w) p * MvPolynomial.eval w (dehomog (MvPolynomial.X 2)) =
        MvPolynomial.eval (lift3 w) p * MvPolynomial.eval (lift3 w) (MvPolynomial.X 2)
      rw [dehomog_X_2, MvPolynomial.eval_X, MvPolynomial.eval_X, lift3_two]
    · change MvPolynomial.eval (lift3 w) p * MvPolynomial.eval w (dehomog (MvPolynomial.X 3)) =
        MvPolynomial.eval (lift3 w) p * MvPolynomial.eval (lift3 w) (MvPolynomial.X 3)
      rw [dehomog_X_3, map_one, MvPolynomial.eval_X, lift3_three]

lemma dehomog_pderiv (i : Fin 3) (Q : MvPolynomial (Fin 4) ℂ) :
    dehomog (MvPolynomial.pderiv ⟨i.val, by omega⟩ Q) = MvPolynomial.pderiv i (dehomog Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    fin_cases j
    · change dehomog p * dehomog (MvPolynomial.pderiv ⟨i.val, by omega⟩ (MvPolynomial.X 0)) +
        dehomog (MvPolynomial.X 0) * MvPolynomial.pderiv i (dehomog p) =
        dehomog p * MvPolynomial.pderiv i (dehomog (MvPolynomial.X 0)) +
        dehomog (MvPolynomial.X 0) * MvPolynomial.pderiv i (dehomog p)
      rw [dehomog_X_0, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      congr 2; fin_cases i <;> simp
    · change dehomog p * dehomog (MvPolynomial.pderiv ⟨i.val, by omega⟩ (MvPolynomial.X 1)) +
        dehomog (MvPolynomial.X 1) * MvPolynomial.pderiv i (dehomog p) =
        dehomog p * MvPolynomial.pderiv i (dehomog (MvPolynomial.X 1)) +
        dehomog (MvPolynomial.X 1) * MvPolynomial.pderiv i (dehomog p)
      rw [dehomog_X_1, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      congr 2; fin_cases i <;> simp
    · change dehomog p * dehomog (MvPolynomial.pderiv ⟨i.val, by omega⟩ (MvPolynomial.X 2)) +
        dehomog (MvPolynomial.X 2) * MvPolynomial.pderiv i (dehomog p) =
        dehomog p * MvPolynomial.pderiv i (dehomog (MvPolynomial.X 2)) +
        dehomog (MvPolynomial.X 2) * MvPolynomial.pderiv i (dehomog p)
      rw [dehomog_X_2, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      congr 2; fin_cases i <;> simp
    · change dehomog p * dehomog (MvPolynomial.pderiv ⟨i.val, by omega⟩ (MvPolynomial.X 3)) +
        dehomog (MvPolynomial.X 3) * MvPolynomial.pderiv i (dehomog p) =
        dehomog p * MvPolynomial.pderiv i (dehomog (MvPolynomial.X 3)) +
        dehomog (MvPolynomial.X 3) * MvPolynomial.pderiv i (dehomog p)
      have hne : (3 : Fin 4) ≠ ⟨i.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [dehomog_X_3, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, map_zero,
        Derivation.map_one_eq_zero, mul_zero]

lemma eval_smul_of_isHomogeneous {ι : Type*} [Fintype ι] {Q : MvPolynomial ι ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) Q = c ^ k * MvPolynomial.eval z Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ x : ι, s x = k := by
    have h1 : Finsupp.weight 1 s = k := hQ (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    simpa [smul_eq_mul] using h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

lemma isHomogeneous_pderiv {ι : Type*} {Q : MvPolynomial ι ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (i : ι) :
    (MvPolynomial.pderiv i Q).IsHomogeneous (k - 1) := by
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  have hne : Q.coeff (d + Finsupp.single i 1) ≠ 0 := by
    intro h0; apply hd; rw [h0]; simp
  have hdeg : Finsupp.weight 1 (d + Finsupp.single i 1) = k := hQ hne
  rw [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  omega

/-- Auxiliary theorem: for any `B : ℝ≥0`, there exists a smooth hypersurface `F` in `ℂP³`
with `minSectionDiam F ≤ 4` and `innerDiam (hypersurfaceCone F) > B`. -/
lemma exists_large_diam_small_section (B : ℝ≥0) :
    ∃ F : MvPolynomial (Fin 4) ℂ,
      IsSmoothHypersurface F ∧
      minSectionDiam F ≤ (4 : ℝ≥0∞) ∧
      ((B : ℝ≥0∞) < innerDiam (hypersurfaceCone F)) := by
  obtain ⟨c, hc_pos, ⟨colEquiv⟩⟩ := exists_color_equiv
  have hc_real : (0 : ℝ) < (c : ℝ) := by positivity
  -- Choose M large enough so √M / (32 √(2 * c)) > B and M ≥ 512 * c
  let M : ℕ := max (512 * c) (Nat.ceil ((32 * Real.sqrt (2 * (c : ℝ)) * ((B : ℝ) + 1)) ^ 2) + 10)
  have hM_ge : 512 * c ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by omega
  have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
  let T : ℕ := M * c
  have hT_pos : 0 < T := Nat.mul_pos hM_pos hc_pos
  let m : ℕ := Nat.ceil (6 * Real.sqrt (2 * (T : ℝ))) + 20
  have hm_ge : 20 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * (T : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hρ_sq : (6 / (m : ℝ)) ^ 2 ≤ 1 / (2 * ((M * c : ℕ) : ℝ)) := by
    have hm_ge_sq : 6 * Real.sqrt (2 * (T : ℝ)) ≤ (m : ℝ) := by
      have h1 : 6 * Real.sqrt (2 * (T : ℝ)) ≤ (Nat.ceil (6 * Real.sqrt (2 * (T : ℝ))) : ℝ) := Nat.le_ceil _
      have h2 : (m : ℝ) = (Nat.ceil (6 * Real.sqrt (2 * (T : ℝ))) : ℝ) + 20 := by simp [m]
      linarith
    have h6m : 6 / (m : ℝ) ≤ 1 / Real.sqrt (2 * (T : ℝ)) := by
      rw [div_le_div_iff₀ hm_pos hsqrt_pos]
      linarith
    calc (6 / (m : ℝ)) ^ 2 ≤ (1 / Real.sqrt (2 * (T : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h6m 2
      _ = 1 / (2 * ((M * c : ℕ) : ℝ)) := by
          rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hρ_ge : 1 / (2 * Real.sqrt (2 * (M : ℝ) * (c : ℝ))) ≤ 6 / (m : ℝ) := by
    have hT_eq : 2 * (T : ℝ) = 2 * (M : ℝ) * (c : ℝ) := by dsimp [T]; push_cast; ring
    have hbig : 21 ≤ 6 * Real.sqrt (2 * (T : ℝ)) := by
      have hT_ge : (128 : ℝ) ≤ (T : ℝ) := by
        have h1 : 128 ≤ T := by dsimp [T]; nlinarith [hc_pos]
        exact_mod_cast h1
      have h256 : (16 : ℝ) ≤ Real.sqrt (2 * (T : ℝ)) := by
        have hsq : (16 : ℝ) ^ 2 ≤ 2 * (T : ℝ) := by linarith
        calc (16 : ℝ) = Real.sqrt (16 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (2 * (T : ℝ)) := Real.sqrt_le_sqrt hsq
      linarith
    have hm_le : (m : ℝ) ≤ 12 * Real.sqrt (2 * (T : ℝ)) := by
      have h1 : (Nat.ceil (6 * Real.sqrt (2 * (T : ℝ))) : ℝ) < 6 * Real.sqrt (2 * (T : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (m : ℝ) = (Nat.ceil (6 * Real.sqrt (2 * (T : ℝ))) : ℝ) + 20 := by simp [m]
      linarith
    rw [← hT_eq, div_le_div_iff₀ (by positivity) hm_pos]
    linarith
  have hB_lt_target : (B : ℝ) < (M : ℝ) * (6 / (m : ℝ)) / 16 := by
    have hM_ge2 : (32 * Real.sqrt (2 * (c : ℝ)) * ((B : ℝ) + 1)) ^ 2 < (M : ℝ) := by
      have h1 : (32 * Real.sqrt (2 * (c : ℝ)) * ((B : ℝ) + 1)) ^ 2 ≤
          (Nat.ceil ((32 * Real.sqrt (2 * (c : ℝ)) * ((B : ℝ) + 1)) ^ 2) : ℝ) := Nat.le_ceil _
      have h2_nat : Nat.ceil ((32 * Real.sqrt (2 * (c : ℝ)) * ((B : ℝ) + 1)) ^ 2) + 10 ≤ M :=
        le_max_right (512 * c) _
      have h2 : (Nat.ceil ((32 * Real.sqrt (2 * (c : ℝ)) * ((B : ℝ) + 1)) ^ 2) : ℝ) + 10 ≤ (M : ℝ) := by
        exact_mod_cast h2_nat
      linarith
    have hsqrtM_gt : 32 * Real.sqrt (2 * (c : ℝ)) * ((B : ℝ) + 1) < Real.sqrt (M : ℝ) := by
      have hsq : (32 * Real.sqrt (2 * (c : ℝ)) * ((B : ℝ) + 1)) ^ 2 < (Real.sqrt (M : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hM_real.le]; exact hM_ge2
      nlinarith [Real.sqrt_nonneg (M : ℝ), Real.sqrt_nonneg (2 * (c : ℝ)), NNReal.coe_nonneg B]
    have hprod_sqrt : Real.sqrt (2 * (M : ℝ) * (c : ℝ)) =
        Real.sqrt (M : ℝ) * Real.sqrt (2 * (c : ℝ)) := by
      have : 2 * (M : ℝ) * (c : ℝ) = (M : ℝ) * (2 * (c : ℝ)) := by ring
      rw [this, Real.sqrt_mul hM_real.le]
    have h1 : (M : ℝ) * (1 / (2 * Real.sqrt (2 * (M : ℝ) * (c : ℝ)))) / 16 ≤
        (M : ℝ) * (6 / (m : ℝ)) / 16 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hρ_ge hM_real.le
    have h2 : (M : ℝ) * (1 / (2 * Real.sqrt (2 * (M : ℝ) * (c : ℝ)))) / 16 =
        Real.sqrt (M : ℝ) / (32 * Real.sqrt (2 * (c : ℝ))) := by
      rw [hprod_sqrt]
      have hM_sq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_real.le
      have hsM : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_real).ne'
      have hsc : Real.sqrt (2 * (c : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsM, hsc]
      nlinarith [hM_sq]
    have h3 : (B : ℝ) + 1 < Real.sqrt (M : ℝ) / (32 * Real.sqrt (2 * (c : ℝ))) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  -- Construct the labyrinth polynomial P
  obtain ⟨P, hP_ball, hP_caps⟩ := exists_labyrinth_poly c hc_pos M hM_pos m hm_ge hρ_sq colEquiv
  -- Homogenize and perturb P to a smooth degree-d hypersurface F
  set D : ℕ := max P.totalDegree 1
  have hP_deg : P.totalDegree ≤ D := le_max_left _ _
  have hD_pos : 1 ≤ D := le_max_right _ _
  set d : ℕ := D + 2
  have hd_ge3 : 3 ≤ d := by omega
  let P_hom : MvPolynomial (Fin 4) ℂ := homog D P
  have hP_hom_deg : P_hom.IsHomogeneous D := isHomogeneous_homog hP_deg
  let ε : ℂ := (1 / 1000 : ℂ)
  let δ₂ : ℂ := (1 / 1000 : ℂ)
  have hε_ne : ε ≠ 0 := by norm_num [ε]
  have hδ₂_ne : δ₂ ≠ 0 := by norm_num [δ₂]
  have hε_norm : ‖ε‖ = 1 / 1000 := by norm_num [ε]
  have hδ₂_norm : ‖δ₂‖ = 1 / 1000 := by norm_num [δ₂]
  let f₀ : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.C ε * (MvPolynomial.X 0 ^ d + MvPolynomial.X 1 ^ d) +
    P + MvPolynomial.C δ₂ * MvPolynomial.X 2 ^ (d - 1)
  let q : Fin 4 → MvPolynomial (Fin 3) ℂ := fun i =>
    if i = 0 then -(MvPolynomial.pderiv 0 f₀)
    else if i = 1 then -(MvPolynomial.pderiv 1 f₀)
    else if i = 2 then -(MvPolynomial.pderiv 2 f₀)
    else MvPolynomial.X 0 * MvPolynomial.pderiv 0 f₀ +
         MvPolynomial.X 1 * MvPolynomial.pderiv 1 f₀ +
         MvPolynomial.X 2 * MvPolynomial.pderiv 2 f₀ - f₀
  obtain ⟨a, ha_small, ha_not_range⟩ :=
    exists_not_mem_range_poly_map q (show (0 : ℝ) < 1 / 1000 by norm_num)
  let F : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.C ε * (MvPolynomial.X 0 ^ d + MvPolynomial.X 1 ^ d) +
    MvPolynomial.X 3 ^ 2 * P_hom +
    MvPolynomial.C δ₂ * MvPolynomial.X 3 * MvPolynomial.X 2 ^ (d - 1) +
    MvPolynomial.C (a 0) * MvPolynomial.X 0 * MvPolynomial.X 3 ^ (d - 1) +
    MvPolynomial.C (a 1) * MvPolynomial.X 1 * MvPolynomial.X 3 ^ (d - 1) +
    MvPolynomial.C (a 2) * MvPolynomial.X 2 * MvPolynomial.X 3 ^ (d - 1) +
    MvPolynomial.C (a 3) * MvPolynomial.X 3 ^ d
  -- Property 1: F is homogeneous of degree d
  have hF_hom : F.IsHomogeneous d := by
    have hX : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 :=
      fun i => MvPolynomial.isHomogeneous_X ℂ i
    have hC : ∀ c : ℂ, (MvPolynomial.C c : MvPolynomial (Fin 4) ℂ).IsHomogeneous 0 :=
      fun c => MvPolynomial.isHomogeneous_C _ c
    have h1 : (MvPolynomial.C ε * (MvPolynomial.X (0 : Fin 4) ^ d + MvPolynomial.X (1 : Fin 4) ^ d) :
        MvPolynomial (Fin 4) ℂ).IsHomogeneous d := by
      have h := (hC ε).mul (((hX 0).pow d).add ((hX 1).pow d))
      have hdeg : 0 + 1 * d = d := by omega
      rwa [hdeg] at h
    have h2 : (MvPolynomial.X (3 : Fin 4) ^ 2 * P_hom : MvPolynomial (Fin 4) ℂ).IsHomogeneous d := by
      have h := ((hX 3).pow 2).mul hP_hom_deg
      have hdeg : 1 * 2 + D = d := by omega
      rwa [hdeg] at h
    have h3 : (MvPolynomial.C δ₂ * MvPolynomial.X (3 : Fin 4) * MvPolynomial.X (2 : Fin 4) ^ (d - 1) :
        MvPolynomial (Fin 4) ℂ).IsHomogeneous d := by
      have h := ((hC δ₂).mul (hX 3)).mul ((hX 2).pow (d - 1))
      have hdeg : 0 + 1 + 1 * (d - 1) = d := by omega
      rwa [hdeg] at h
    have hlin : ∀ (c : ℂ) (i : Fin 4),
        (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X (3 : Fin 4) ^ (d - 1) :
          MvPolynomial (Fin 4) ℂ).IsHomogeneous d := by
      intro c i
      have h := ((hC c).mul (hX i)).mul ((hX 3).pow (d - 1))
      have hdeg : 0 + 1 + 1 * (d - 1) = d := by omega
      rwa [hdeg] at h
    have h7 : (MvPolynomial.C (a 3) * MvPolynomial.X (3 : Fin 4) ^ d :
        MvPolynomial (Fin 4) ℂ).IsHomogeneous d := by
      have h := (hC (a 3)).mul ((hX 3).pow d)
      have hdeg : 0 + 1 * d = d := by omega
      rwa [hdeg] at h
    exact (((((h1.add h2).add h3).add (hlin (a 0) 0)).add (hlin (a 1) 1)).add (hlin (a 2) 2)).add h7
  -- Property 2: dehomog F = f₀ + a₀ X₀ + a₁ X₁ + a₂ X₂ + a₃
  have hdehomog_F : dehomog F = f₀ +
      MvPolynomial.C (a 0) * MvPolynomial.X 0 +
      MvPolynomial.C (a 1) * MvPolynomial.X 1 +
      MvPolynomial.C (a 2) * MvPolynomial.X 2 +
      MvPolynomial.C (a 3) := by
    have hdehomog_P : dehomog P_hom = P := by
      dsimp [P_hom, homog]
      rw [map_sum]
      conv_rhs => rw [MvPolynomial.as_sum P]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes, MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_four,
        Fin.prod_univ_three]
      have h0 : homogExp D s 0 = s 0 := homogExp_apply_lt D s 0
      have h1 : homogExp D s 1 = s 1 := homogExp_apply_lt D s 1
      have h2 : homogExp D s 2 = s 2 := homogExp_apply_lt D s 2
      simp only [map_pow, dehomog_X_0, dehomog_X_1, dehomog_X_2, dehomog_X_3, one_pow, mul_one,
        h0, h1, h2]
    simp only [F, f₀, map_add, map_mul, map_pow, dehomog_C, dehomog_X_0, dehomog_X_1, dehomog_X_2,
      dehomog_X_3, hdehomog_P, one_pow, one_mul, mul_one]
  -- Property 3: eval on z₃ = 0
  have hF_z3_zero : ∀ z : Fin 4 → ℂ, z 3 = 0 → MvPolynomial.eval z F = ε * (z 0 ^ d + z 1 ^ d) := by
    intro z hz3
    have hd1 : d - 1 ≠ 0 := by omega
    have hd0 : d ≠ 0 := by omega
    simp [F, hz3, zero_pow hd1, zero_pow hd0]
  -- Property 4: IsSmoothHypersurface F
  have hSmooth : IsSmoothHypersurface F := by
    refine ⟨d, by omega, hF_hom, ?_⟩
    intro z hz_ne hFz
    by_cases hz3 : z 3 = 0
    · -- Region 1: z 3 = 0
      have hd1 : d - 1 ≠ 0 := by omega
      have hd2 : d - 2 ≠ 0 := by omega
      have hd0 : d ≠ 0 := by omega
      have hp0 : MvPolynomial.eval z (MvPolynomial.pderiv 0 F) = ε * (d : ℂ) * z 0 ^ (d - 1) := by
        simp only [F, map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
          nsmul_eq_mul, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
          Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
          Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
          map_mul, map_pow, map_zero, map_one, map_natCast, MvPolynomial.eval_C,
          MvPolynomial.eval_X, hz3, zero_pow hd1, zero_pow hd0, zero_pow (by norm_num : 2 ≠ 0)]
        ring
      have hp1 : MvPolynomial.eval z (MvPolynomial.pderiv 1 F) = ε * (d : ℂ) * z 1 ^ (d - 1) := by
        simp only [F, map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
          nsmul_eq_mul, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
          Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
          Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
          map_mul, map_pow, map_zero, map_one, map_natCast, MvPolynomial.eval_C,
          MvPolynomial.eval_X, hz3, zero_pow hd1, zero_pow hd0, zero_pow (by norm_num : 2 ≠ 0)]
        ring
      have hp3 : MvPolynomial.eval z (MvPolynomial.pderiv 3 F) = δ₂ * z 2 ^ (d - 1) := by
        have hdm1 : (d - 1) - 1 ≠ 0 := by omega
        simp only [F, map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
          nsmul_eq_mul, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
          Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
          Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
          map_mul, map_pow, map_zero, map_one, map_natCast, MvPolynomial.eval_C,
          MvPolynomial.eval_X, hz3, zero_pow hd1, zero_pow hdm1, zero_pow (by norm_num : 2 ≠ 0),
          zero_pow (by norm_num : 2 - 1 ≠ 0)]
        ring
      by_cases hz0 : z 0 ≠ 0
      · refine ⟨0, ?_⟩
        rw [hp0]
        exact mul_ne_zero (mul_ne_zero hε_ne (by exact_mod_cast hd0)) (pow_ne_zero _ hz0)
      · push Not at hz0
        by_cases hz1 : z 1 ≠ 0
        · refine ⟨1, ?_⟩
          rw [hp1]
          exact mul_ne_zero (mul_ne_zero hε_ne (by exact_mod_cast hd0)) (pow_ne_zero _ hz1)
        · push Not at hz1
          have hz2 : z 2 ≠ 0 := by
            intro h2; apply hz_ne; ext i; fin_cases i <;> simp [hz0, hz1, h2, hz3]
          refine ⟨3, ?_⟩
          rw [hp3]
          exact mul_ne_zero hδ₂_ne (pow_ne_zero _ hz2)
    · -- Region 2: z 3 ≠ 0
      by_contra hall
      push Not at hall
      let w : Fin 3 → ℂ := (z 3)⁻¹ • proj3 z
      have hz_eq : z = z 3 • lift3 w := eq_smul_lift3 hz3
      have hfw : MvPolynomial.eval w (dehomog F) = 0 := by
        rw [eval_dehomog]
        have h1 : MvPolynomial.eval z F = z 3 ^ d * MvPolynomial.eval (lift3 w) F := by
          conv_lhs => rw [hz_eq]
          exact eval_smul_of_isHomogeneous hF_hom (z 3) (lift3 w)
        rw [hFz] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero d hz3)
      have hpw : ∀ i : Fin 3, MvPolynomial.eval w (MvPolynomial.pderiv i (dehomog F)) = 0 := by
        intro i
        rw [← dehomog_pderiv i F, eval_dehomog]
        have hhom_p := isHomogeneous_pderiv hF_hom ⟨i.val, by omega⟩
        have h1 : MvPolynomial.eval z (MvPolynomial.pderiv ⟨i.val, by omega⟩ F) =
            z 3 ^ (d - 1) * MvPolynomial.eval (lift3 w) (MvPolynomial.pderiv ⟨i.val, by omega⟩ F) := by
          conv_lhs => rw [hz_eq]
          exact eval_smul_of_isHomogeneous hhom_p (z 3) (lift3 w)
        rw [hall ⟨i.val, by omega⟩] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero (d - 1) hz3)
      have ha0 : a 0 = -(MvPolynomial.eval w (MvPolynomial.pderiv 0 f₀)) := by
        have h0 := hpw 0
        rw [hdehomog_F] at h0
        simp only [map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
          MvPolynomial.eval_C, mul_zero, add_zero, mul_one] at h0
        exact eq_neg_of_add_eq_zero_right h0
      have ha1 : a 1 = -(MvPolynomial.eval w (MvPolynomial.pderiv 1 f₀)) := by
        have h1 := hpw 1
        rw [hdehomog_F] at h1
        simp only [map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
          MvPolynomial.eval_C, mul_zero, add_zero, mul_one] at h1
        exact eq_neg_of_add_eq_zero_right h1
      have ha2 : a 2 = -(MvPolynomial.eval w (MvPolynomial.pderiv 2 f₀)) := by
        have h2 := hpw 2
        rw [hdehomog_F] at h2
        simp only [map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
          MvPolynomial.eval_C, mul_zero, add_zero, mul_one] at h2
        exact eq_neg_of_add_eq_zero_right h2
      have ha3 : a 3 = w 0 * MvPolynomial.eval w (MvPolynomial.pderiv 0 f₀) +
          w 1 * MvPolynomial.eval w (MvPolynomial.pderiv 1 f₀) +
          w 2 * MvPolynomial.eval w (MvPolynomial.pderiv 2 f₀) - MvPolynomial.eval w f₀ := by
        rw [hdehomog_F] at hfw
        simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hfw
        rw [ha0, ha1, ha2] at hfw
        linear_combination hfw
      apply ha_not_range
      refine ⟨w, ?_⟩
      ext i; fin_cases i
      · simp [q, ha0]
      · simp [q, ha1]
      · simp [q, ha2]
      · simp [q, ha3]
  -- Property 5: minSectionDiam F ≤ 4
  have hMinDiam : minSectionDiam F ≤ (4 : ℝ≥0∞) := by
    calc minSectionDiam F ≤ ENNReal.ofReal Real.pi :=
          minSectionDiam_le_pi F d (by omega) ε hε_ne hF_z3_zero
      _ ≤ ENNReal.ofReal 4 := ENNReal.ofReal_le_ofReal Real.pi_lt_four.le
      _ = (4 : ℝ≥0∞) := by norm_num
  -- Property 6: Perturbation bound on B̄(0, 1)
  have hF_pert : ∀ w : Fin 3 → ℂ, hermNorm w ≤ 1 →
      ‖MvPolynomial.eval (lift3 w) F - MvPolynomial.eval w P‖ ≤ 1 / 100 := by
    intro w hw
    rw [← eval_dehomog, hdehomog_F]
    have hdiff : MvPolynomial.eval w (f₀ + MvPolynomial.C (a 0) * MvPolynomial.X 0 +
        MvPolynomial.C (a 1) * MvPolynomial.X 1 + MvPolynomial.C (a 2) * MvPolynomial.X 2 +
        MvPolynomial.C (a 3)) - MvPolynomial.eval w P =
        ε * w 0 ^ d + ε * w 1 ^ d + δ₂ * w 2 ^ (d - 1) +
        a 0 * w 0 + a 1 * w 1 + a 2 * w 2 + a 3 := by
      simp only [f₀, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    rw [hdiff]
    have hw0 : ‖w 0‖ ≤ 1 := le_trans (hermNorm_coord_le w 0) hw
    have hw1 : ‖w 1‖ ≤ 1 := le_trans (hermNorm_coord_le w 1) hw
    have hw2 : ‖w 2‖ ≤ 1 := le_trans (hermNorm_coord_le w 2) hw
    have hb0 : ‖ε * w 0 ^ d‖ ≤ 1 / 1000 := by
      rw [norm_mul, norm_pow, hε_norm]
      have : ‖w 0‖ ^ d ≤ 1 := pow_le_one₀ (norm_nonneg _) hw0
      linarith
    have hb1 : ‖ε * w 1 ^ d‖ ≤ 1 / 1000 := by
      rw [norm_mul, norm_pow, hε_norm]
      have : ‖w 1‖ ^ d ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1
      linarith
    have hb2 : ‖δ₂ * w 2 ^ (d - 1)‖ ≤ 1 / 1000 := by
      rw [norm_mul, norm_pow, hδ₂_norm]
      have : ‖w 2‖ ^ (d - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hw2
      linarith
    have ha0' : ‖a 0 * w 0‖ ≤ 1 / 1000 := by
      rw [norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left hw0 (norm_nonneg _)) (by rw [mul_one]; exact (ha_small 0).le)
    have ha1' : ‖a 1 * w 1‖ ≤ 1 / 1000 := by
      rw [norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left hw1 (norm_nonneg _)) (by rw [mul_one]; exact (ha_small 1).le)
    have ha2' : ‖a 2 * w 2‖ ≤ 1 / 1000 := by
      rw [norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left hw2 (norm_nonneg _)) (by rw [mul_one]; exact (ha_small 2).le)
    have ha3' : ‖a 3‖ ≤ 1 / 1000 := (ha_small 3).le
    have hsum := norm_add_le (ε * w 0 ^ d + ε * w 1 ^ d + δ₂ * w 2 ^ (d - 1) +
      a 0 * w 0 + a 1 * w 1 + a 2 * w 2) (a 3)
    have hsum2 := norm_add_le (ε * w 0 ^ d + ε * w 1 ^ d + δ₂ * w 2 ^ (d - 1) +
      a 0 * w 0 + a 1 * w 1) (a 2 * w 2)
    have hsum3 := norm_add_le (ε * w 0 ^ d + ε * w 1 ^ d + δ₂ * w 2 ^ (d - 1) +
      a 0 * w 0) (a 1 * w 1)
    have hsum4 := norm_add_le (ε * w 0 ^ d + ε * w 1 ^ d + δ₂ * w 2 ^ (d - 1)) (a 0 * w 0)
    have hsum5 := norm_add_le (ε * w 0 ^ d + ε * w 1 ^ d) (δ₂ * w 2 ^ (d - 1))
    have hsum6 := norm_add_le (ε * w 0 ^ d) (ε * w 1 ^ d)
    linarith
  -- Property 7: F vanishes at some x₀ = lift3 (w*, 0, 0) with ‖w*‖ < 1/4
  let g_slice : Polynomial ℂ :=
    MvPolynomial.aeval (fun i : Fin 3 => if i = 0 then Polynomial.X else 0) (dehomog F)
  have hg_eval : ∀ w : ℂ, g_slice.eval w =
      MvPolynomial.eval (lift3 (fun i : Fin 3 => if i = 0 then w else 0)) F := by
    intro w
    rw [← eval_dehomog]
    dsimp [g_slice]
    have hcomp : Polynomial.evalRingHom w = (Polynomial.aeval w).toRingHom := rfl
    change (Polynomial.aeval w) (MvPolynomial.aeval (fun i : Fin 3 => if i = 0 then Polynomial.X else 0) (dehomog F)) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have heq : (fun i : Fin 3 => (Polynomial.aeval w) (if i = 0 then (Polynomial.X : Polynomial ℂ) else 0)) =
        (fun i : Fin 3 => if i = 0 then w else 0) := by
      ext i; fin_cases i <;> simp
    rw [heq]
    rfl
  have hg_close : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → ‖g_slice.eval w - w‖ ≤ 1 / 16 + 1 / 100 := by
    intro w hw
    rw [hg_eval]
    let v : Fin 3 → ℂ := fun i => if i = 0 then w else 0
    have hv_norm : hermNorm v = ‖w‖ := by
      have hsq : hermNorm v ^ 2 = ‖w‖ ^ 2 := by
        rw [hermNorm_sq, Fin.sum_univ_three]; simp [v]
      exact (sq_eq_sq₀ (hermNorm_nonneg v) (norm_nonneg w)).mp hsq
    have hv14 : hermNorm v ≤ 1 / 4 := by rw [hv_norm]; exact hw
    have hv1 : hermNorm v ≤ 1 := by linarith
    have h1 := hF_pert v hv1
    have h2 := hP_ball v hv14
    have hv0 : v 0 = w := rfl
    rw [hv0] at h2
    have htri := norm_add_le (MvPolynomial.eval (lift3 v) F - MvPolynomial.eval v P)
      (MvPolynomial.eval v P - w)
    rw [sub_add_sub_cancel] at htri
    linarith
  obtain ⟨w_star, hw_star_lt, hw_star_root⟩ := exists_root_in_ball_of_poly g_slice
    (by
      have h0 := hg_close 0 (by norm_num)
      rw [sub_zero] at h0
      linarith)
    (by
      intro w hw
      have h1 := hg_close w (le_of_eq hw)
      have htri := norm_sub_norm_le w (w - g_slice.eval w)
      rw [sub_sub_cancel, norm_sub_rev, hw] at htri
      linarith)
  -- Property 8: Lower bound on innerDiam (hypersurfaceCone F)
  let x₀ : Fin 4 → ℂ := lift3 (fun i : Fin 3 => if i = 0 then w_star else 0)
  let y₀ : Fin 4 → ℂ := fun i => if i = 2 then 1 else 0
  have hx₀_mem : x₀ ∈ hypersurfaceCone F := by
    refine ⟨lift3_ne_zero _, ?_⟩
    rw [← hg_eval w_star, hw_star_root]
  have hy₀_mem : y₀ ∈ hypersurfaceCone F := by
    refine ⟨by intro h; have := congr_fun h 2; simp [y₀] at this, ?_⟩
    rw [hF_z3_zero y₀ (by simp [y₀])]
    simp [y₀, zero_pow (by omega : d ≠ 0)]
  have hdist_ge : ENNReal.ofReal ((M : ℝ) * (6 / (m : ℝ)) / 16) ≤
      innerDist (hypersurfaceCone F) x₀ y₀ := by
    unfold innerDist
    refine le_iInf fun γ => le_iInf fun hγ => ?_
    apply labyrinth_pathLength_ge c hc_pos M hM_ge m hm_ge hρ_ge colEquiv γ
    · intro t; exact (hγ t).1
    · rw [γ.source]; simp [x₀]
    · rw [γ.source]
      have hp : proj3 x₀ = fun i : Fin 3 => if i = 0 then w_star else 0 := by
        ext i; fin_cases i <;> simp [proj3, x₀]
      rw [hp]
      have hsq : hermNorm (fun i : Fin 3 => if i = 0 then w_star else 0) ^ 2 = ‖w_star‖ ^ 2 := by
        rw [hermNorm_sq, Fin.sum_univ_three]; simp
      have hn : hermNorm (fun i : Fin 3 => if i = 0 then w_star else 0) = ‖w_star‖ :=
        (sq_eq_sq₀ (hermNorm_nonneg _) (norm_nonneg w_star)).mp hsq
      rw [hn]
      have hx3 : x₀ 3 = 1 := rfl
      rw [hx3, norm_one, mul_one]
      linarith
    · rw [γ.target]; simp [y₀]
    · intro t ht3 b j
      dsimp only
      intro u hu hcap
      set s : ℕ := b.val * c + j.val
      set R : ℝ := 1 / 2 + ((s : ℝ) + 1) / (2 * ((M * c : ℕ) : ℝ))
      set w : Fin 3 → ℂ := (γ t 3)⁻¹ • proj3 (γ t)
      have hP_ge : 2 ≤ ‖MvPolynomial.eval w P‖ := hP_caps b j u hu w hcap
      have hw1 : hermNorm w ≤ 1 := by
        rw [hcap.1]
        dsimp [R, s]
        have hs_lt : b.val * c + j.val < M * c := by
          have h1 : b.val * c + j.val < b.val * c + c :=
            Nat.add_lt_add_left j.isLt _
          have h2 : (b.val + 1) * c ≤ M * c := Nat.mul_le_mul_right c b.isLt
          linarith
        have hle : ((b.val * c + j.val : ℕ) : ℝ) + 1 ≤ ((M * c : ℕ) : ℝ) := by
          exact_mod_cast hs_lt
        have hdiv : (((b.val * c + j.val : ℕ) : ℝ) + 1) / (2 * ((M * c : ℕ) : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        push_cast at hdiv ⊢
        linarith
      have hpert := hF_pert w hw1
      have hF_zero : MvPolynomial.eval (lift3 w) F = 0 := by
        have h1 : MvPolynomial.eval (γ t) F = γ t 3 ^ d * MvPolynomial.eval (lift3 w) F := by
          conv_lhs => rw [eq_smul_lift3 ht3]
          exact eval_smul_of_isHomogeneous hF_hom (γ t 3) (lift3 w)
        rw [(hγ t).2] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero d ht3)
      rw [hF_zero, zero_sub, norm_neg] at hpert
      linarith
  have hdiam_gt : (B : ℝ≥0∞) < innerDiam (hypersurfaceCone F) := by
    have hB_eq : (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [hB_eq]
    calc ENNReal.ofReal (B : ℝ)
        < ENNReal.ofReal ((M : ℝ) * (6 / (m : ℝ)) / 16) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hB_lt_target
      _ ≤ innerDist (hypersurfaceCone F) x₀ y₀ := hdist_ge
      _ ≤ innerDiam (hypersurfaceCone F) :=
          le_iSup_of_le x₀ (le_iSup_of_le hx₀_mem (le_iSup_of_le y₀ (le_iSup_of_le hy₀_mem le_rfl)))
  exact ⟨F, hSmooth, hMinDiam, hdiam_gt⟩

theorem disproof : ¬ Claim := by
  intro hClaim
  obtain ⟨B, hB⟩ := hClaim 3 (by norm_num) ⟨4, by norm_num⟩
  obtain ⟨F, hSmooth, hMin, hDiam⟩ := exists_large_diam_small_section B
  exact not_le_of_gt hDiam (hB F hSmooth hMin)

end FinalDisproof

end Mo446395Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446395.main) :=
  Mo446395Disproof.disproof
