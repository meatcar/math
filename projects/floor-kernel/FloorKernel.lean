import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Kernels of floor matrices

For `g : ℕ → K`, the symmetric matrix `S_n(g)` on the labels `1, …, n` has entries
`g (⌊max i j / min i j⌋)`. Let `P_n` be the primes `p` with `n / 2 + 1 < p ≤ n`.

* `card_sub_one_le_finrank_ker`: `#P_n - 1 ≤ dim ker S_n(g)`, for every `n` and every field `K`.
* `det_eq_zero`: `det S_n(g) = 0` whenever `#P_n ≥ 2`.
* `det_eq_zero_int`: the same for `g : ℕ → ℤ` and the integer determinant.

The proof: for a prime `q ∈ P_n`, column `q` minus column `q - 1` of `S_n(g)` is
`(g q - g (q - 1)) e_1`. The vectors `e_q - e_{q-1}` for `q ∈ P_n` therefore span a
space of dimension `#P_n` that maps into the kernel after subtracting the functional
`x ↦ Σ_q (g q - g (q - 1)) x_q`, which has rank at most one.
-/

open Finset Matrix

namespace FloorKernel

/-- The labels `1, …, n`, which index the rows and columns of the matrices below. -/
abbrev Labels (n : ℕ) := ↥(Icc 1 n)

/-- The matrix `S_n(g)` with `(S_n(g))_{ij} = g (⌊max i j / min i j⌋)`. -/
def floorMatrix {K : Type*} (g : ℕ → K) (n : ℕ) : Matrix (Labels n) (Labels n) K :=
  fun i j => g (max i.val j.val / min i.val j.val)

/-- The primes `p` with `n / 2 + 1 < p ≤ n`. -/
def primeLabels (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun p => p.Prime ∧ n / 2 + 1 < p

lemma mem_primeLabels {n p : ℕ} : p ∈ primeLabels n ↔ p.Prime ∧ n / 2 + 1 < p ∧ p ≤ n := by
  unfold primeLabels
  rw [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, h2⟩, hp, hl⟩
    exact ⟨hp, hl, h2⟩
  · rintro ⟨hp, hl, h2⟩
    exact ⟨⟨by have := hp.two_le; omega, h2⟩, hp, hl⟩

/-- A sum over a finset of naturals that keeps only the term at `m`. -/
lemma sum_ite_eq_apply {K : Type*} [AddCommMonoid K] (s : Finset ℕ) {m : ℕ} (hm : m ∈ s)
    (F : ↥s → K) :
    ∑ j : ↥s, (if j.val = m then F j else 0) = F ⟨m, hm⟩ := by
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro b _ hb
    exact if_neg fun h => hb (Subtype.ext h)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The mirror image of `sum_ite_eq_apply`, with the condition written `m = j.val`. -/
lemma sum_ite_eq_apply' {K : Type*} [AddCommMonoid K] (s : Finset ℕ) {m : ℕ} (hm : m ∈ s)
    (F : ↥s → K) :
    ∑ j : ↥s, (if m = j.val then F j else 0) = F ⟨m, hm⟩ := by
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro b _ hb
    exact if_neg fun h => hb (Subtype.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

section Columns

variable {K : Type*} [AddCommGroup K] (g : ℕ → K)

/-- Columns `q` and `q - 1` of `S_n(g)` agree in every row except row `1`, for a prime `q`
in `P_n`. In row `1` they differ by `g q - g (q - 1)`. -/
lemma column_sub {n q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hP : n / 2 + 1 < q)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    g (max i q / min i q) - g (max i (q - 1) / min i (q - 1)) =
      if i = 1 then g q - g (q - 1) else 0 := by
  by_cases h1 : i = 1
  · subst h1
    rw [if_pos rfl, max_eq_right (by omega : 1 ≤ q), min_eq_left (by omega : 1 ≤ q),
      max_eq_right (by omega : 1 ≤ q - 1), min_eq_left (by omega : 1 ≤ q - 1),
      Nat.div_one, Nat.div_one]
  rw [if_neg h1, sub_eq_zero]
  congr 1
  rcases (show i + 2 ≤ q ∨ i = q - 1 ∨ i = q ∨ q < i by omega) with h | h | h | h
  · -- Here 2 ≤ i ≤ q - 2, so i does not divide the prime q, and q / i = (q - 1) / i.
    have hnd : ¬ i ∣ q := fun hd => by
      rcases hq.eq_one_or_self_of_dvd i hd with h' | h' <;> omega
    have hr : q % i ≠ 0 := fun hm => hnd (Nat.dvd_of_mod_eq_zero hm)
    have hdm := Nat.div_add_mod q i
    have hrl := Nat.mod_lt q (by omega : 0 < i)
    have hsub : q - 1 = i * (q / i) + (q % i - 1) := by omega
    rw [max_eq_right (by omega : i ≤ q), min_eq_left (by omega : i ≤ q),
      max_eq_right (by omega : i ≤ q - 1), min_eq_left (by omega : i ≤ q - 1), hsub,
      Nat.mul_add_div (by omega : 0 < i), Nat.div_eq_of_lt (by omega : q % i - 1 < i)]
    simp
  · -- i = q - 1: both quotients are 1.
    have e : q / (q - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h, max_eq_right (by omega : q - 1 ≤ q), min_eq_left (by omega : q - 1 ≤ q), max_self,
      min_self, Nat.div_self (by omega : 0 < q - 1), e]
  · -- i = q: both quotients are 1.
    have e : q / (q - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h, max_self, min_self, Nat.div_self (by omega : 0 < q),
      max_eq_left (by omega : q - 1 ≤ q), min_eq_right (by omega : q - 1 ≤ q), e]
  · -- q < i ≤ n: both quotients are 1, since n < 2q - 2.
    have e1 : i / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have e2 : i / (q - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [max_eq_left (by omega : q ≤ i), min_eq_right (by omega : q ≤ i),
      max_eq_left (by omega : q - 1 ≤ i), min_eq_right (by omega : q - 1 ≤ i), e1, e2]

end Columns

/-- Two consecutive integers cannot both be prime when the smaller one lies in `P_n`. -/
lemma not_consecutive_primes {n q : ℕ} (hq : q.Prime) (hr : (q + 1).Prime)
    (hP : n / 2 + 1 < q) (hqn : q ≤ n) : False := by
  have h2 := hq.two_le
  rcases hq.eq_two_or_odd with h | h <;> rcases hr.eq_two_or_odd with h' | h' <;> omega

/-- The columns `e_q - e_{q-1}`, for the primes `q` of `P_n`. -/
def differences (K : Type*) [Ring K] (n : ℕ) : Matrix (Labels n) (↥(primeLabels n)) K :=
  fun j q => (if j.val = q.val then 1 else 0) - (if j.val = q.val - 1 then 1 else 0)

lemma prime_facts {n : ℕ} (q : ↥(primeLabels n)) :
    q.val.Prime ∧ 3 ≤ q.val ∧ q.val ≤ n ∧ n / 2 + 1 < q.val := by
  obtain ⟨hq, hP, hqn⟩ := mem_primeLabels.mp q.property
  refine ⟨hq, ?_, hqn, hP⟩
  have := hq.two_le
  rcases hq.eq_two_or_odd with h | h <;> omega

/-- `S_n(g) (e_q - e_{q-1})` is `(g q - g (q - 1)) e_1`. -/
lemma floorMatrix_mul_differences {K : Type*} [Ring K] (g : ℕ → K) {n : ℕ}
    (i : Labels n) (q : ↥(primeLabels n)) :
    (floorMatrix g n * differences K n) i q =
      if i.val = 1 then g q.val - g (q.val - 1) else 0 := by
  obtain ⟨hq, h3, hqn, hP⟩ := prime_facts q
  have hqm : q.val ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, hqn⟩
  have hm : q.val - 1 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, by omega⟩
  have hi := mem_Icc.mp i.property
  simp only [Matrix.mul_apply, differences, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib]
  rw [sum_ite_eq_apply _ hqm, sum_ite_eq_apply _ hm]
  exact column_sub g hq h3 hP hi.1 hi.2

/-- Every vector `x` with `Σ_q (g q - g (q - 1)) x_q = 0` lies in the kernel of `S_n(g)`
after the change of variables `x ↦ Σ_q x_q (e_q - e_{q-1})`. -/
lemma floorMatrix_mulVec_differences_eq_zero {K : Type*} [Ring K] (g : ℕ → K) {n : ℕ}
    (x : ↥(primeLabels n) → K) (hx : ∑ q, (g q.val - g (q.val - 1)) * x q = 0) :
    floorMatrix g n *ᵥ (differences K n *ᵥ x) = 0 := by
  rw [Matrix.mulVec_mulVec]
  funext i
  simp only [Matrix.mulVec, dotProduct, floorMatrix_mul_differences, Pi.zero_apply]
  by_cases h : i.val = 1
  · simpa [h] using hx
  · simp [h]

/-- The columns `e_q - e_{q-1}` are linearly independent: the map is injective. -/
lemma differences_mulVec_eq_zero {K : Type*} [Ring K] {n : ℕ} (x : ↥(primeLabels n) → K)
    (h : differences K n *ᵥ x = 0) : x = 0 := by
  funext q
  obtain ⟨hq, h3, hqn, hP⟩ := prime_facts q
  have hqm : q.val ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, hqn⟩
  have h0 := congrFun h ⟨q.val, hqm⟩
  simp only [Matrix.mulVec, dotProduct, differences, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Pi.zero_apply] at h0
  have hz : ∑ r : ↥(primeLabels n), (if q.val = r.val - 1 then x r else 0) = 0 := by
    refine Finset.sum_eq_zero fun r _ => if_neg fun hr => ?_
    obtain ⟨hr', -, -⟩ := mem_primeLabels.mp r.property
    have := hr'.two_le
    exact not_consecutive_primes hq (by rw [show q.val + 1 = r.val by omega]; exact hr') hP hqn
  rw [sum_ite_eq_apply' _ q.property, hz, sub_zero] at h0
  exact h0

/-- `#P_n - 1 ≤ dim ker S_n(g)`. For `#P_n ≤ 1` this is trivial. -/
theorem card_sub_one_le_finrank_ker {K : Type*} [Field K] (g : ℕ → K) (n : ℕ) :
    (primeLabels n).card - 1 ≤
      Module.finrank K (LinearMap.ker (Matrix.toLin' (floorMatrix g n))) := by
  let φ : (↥(primeLabels n) → K) →ₗ[K] K :=
    Fintype.linearCombination K (fun q : ↥(primeLabels n) => g q.val - g (q.val - 1))
  let Φ : (↥(primeLabels n) → K) →ₗ[K] (Labels n → K) := Matrix.toLin' (differences K n)
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank K (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_self] at this
  have hdom : Module.finrank K (↥(primeLabels n) → K) = (primeLabels n).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [hdom] at hrank
  have hmaps : ∀ x ∈ LinearMap.ker φ, Matrix.toLin' (floorMatrix g n) (Φ x) = 0 := by
    intro x hx
    have hx' : ∑ q, (g q.val - g (q.val - 1)) * x q = 0 := by
      have h := LinearMap.mem_ker.mp hx
      simp only [φ, Fintype.linearCombination_apply, smul_eq_mul] at h
      rw [← h]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    simp only [Φ, Matrix.toLin'_apply]
    exact floorMatrix_mulVec_differences_eq_zero g x hx'
  let F : LinearMap.ker φ →ₗ[K] LinearMap.ker (Matrix.toLin' (floorMatrix g n)) :=
    LinearMap.codRestrict _ (Φ.comp (LinearMap.ker φ).subtype) fun x => hmaps x.1 x.2
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : Φ x.1 = 0 := congrArg Subtype.val hx
    apply Subtype.ext
    exact differences_mulVec_eq_zero x.1 (by simpa [Φ] using hx')
  have hle := LinearMap.finrank_le_finrank_of_injective hF
  omega

/-- If `#P_n ≥ 2`, then `S_n(g)` is singular. -/
theorem det_eq_zero {K : Type*} [Field K] (g : ℕ → K) {n : ℕ}
    (h : 2 ≤ (primeLabels n).card) : (floorMatrix g n).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  have hpos : 0 < Module.finrank K (LinearMap.ker (Matrix.toLin' (floorMatrix g n))) := by
    have := card_sub_one_le_finrank_ker g n
    omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨v.1, fun h0 => hv (Subtype.ext h0), ?_⟩
  have hv' := LinearMap.mem_ker.mp v.2
  rwa [Matrix.toLin'_apply] at hv'

/-- Over the integers: if `#P_n ≥ 2`, the integer determinant of `S_n(g)` is zero. -/
theorem det_eq_zero_int (g : ℕ → ℤ) {n : ℕ} (h : 2 ≤ (primeLabels n).card) :
    (floorMatrix g n).det = 0 := by
  have hmat : (Int.castRingHom ℚ).mapMatrix (floorMatrix g n) =
      floorMatrix (fun k => (g k : ℚ)) n := by
    ext i j
    simp [floorMatrix]
  have h1 : ((floorMatrix g n).det : ℚ) =
      ((Int.castRingHom ℚ).mapMatrix (floorMatrix g n)).det :=
    RingHom.map_det (Int.castRingHom ℚ) _
  rw [hmat, det_eq_zero (K := ℚ) (fun k => (g k : ℚ)) h] at h1
  exact_mod_cast h1

/-- The case `g k = k`, with `#P_7 = 2`: the matrix `S_7` is singular. -/
example : (floorMatrix (fun k : ℕ => (k : ℤ)) 7).det = 0 :=
  det_eq_zero_int _ (by decide)

end FloorKernel
