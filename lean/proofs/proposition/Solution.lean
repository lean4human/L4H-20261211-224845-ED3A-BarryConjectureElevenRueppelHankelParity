import Mathlib
import Target

/-!
Barry's Conjecture 11 on the parity of the Rueppel Hankel determinants.

Working over ZMod 2:
1. The Rueppel power series R(X) = sum_{k >= 0} X^(2^k - 1) satisfies
   R(X) * (1 + X * R(X)) = 1 in PowerSeries (ZMod 2).
2. Hence series mod 2 equals 1 + X + X^2 + X^4 * R(X^2), whose odd coefficients
   vanish past index 1 and whose even coefficients satisfy e_0 = e_1 = 1 and
   e_(t+2) = r_t.
3. Splitting the (n+1) x (n+1) Hankel matrix Smat (n+1) into even and odd indices
   yields a block matrix with off-diagonal blocks E00, giving
   det(Smat (n+1)) = 1 + det(Amat p) * det(Bmat q) for n >= 1.
4. Even/odd block splitting gives det(Mh) = det(MH) = 1, det(Mh2) = [m even],
   det(MH3) = [(m/2) even], and det(Bmat m) = det(Cmat m) = [m = 0 or m odd].
5. Unitriangular congruence by the lower-triangular Toeplitz matrix LR reduces
   Amat m to MH (m-1) with entry (0,0) flipped, giving det(Amat m) = [m mod 4 in {0,1}].
6. Combining gives det(Smat (n+1)) = 0 iff n mod 8 in {1, 6}.
-/

private lemma zmod2_neg_one : (-1 : ZMod 2) = 1 := by decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private def rSeq (m : ℕ) : ZMod 2 :=
  if m + 1 = 2 ^ Nat.log2 (m + 1) then 1 else 0

private lemma exists_pow_two_sub_one_iff (m : ℕ) :
    (∃ k : ℕ, m = 2 ^ k - 1) ↔ m + 1 = 2 ^ Nat.log2 (m + 1) := by
  constructor
  · rintro ⟨k, rfl⟩
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h1 : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    rw [h1, Nat.log2_two_pow]
  · intro h
    exact ⟨Nat.log2 (m + 1), by omega⟩

private lemma rSeq_zero : rSeq 0 = 1 := by decide
private lemma rSeq_one : rSeq 1 = 1 := by decide
private lemma rSeq_two : rSeq 2 = 0 := by decide

private lemma log2_two_mul {a : ℕ} (ha : a ≠ 0) : Nat.log2 (2 * a) = Nat.log2 a + 1 := by
  rw [Nat.log2_eq_iff (by omega)]
  have h1 := Nat.log2_self_le ha
  have h2 := Nat.lt_log2_self (n := a)
  constructor
  · rw [pow_succ]; omega
  · rw [pow_succ, pow_succ]; omega

private lemma rSeq_two_mul_add_one (t : ℕ) : rSeq (2 * t + 1) = rSeq t := by
  unfold rSeq
  have h1 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
  rw [h1, log2_two_mul (by omega), pow_succ']
  have hiff : 2 * (t + 1) = 2 * 2 ^ Nat.log2 (t + 1) ↔ t + 1 = 2 ^ Nat.log2 (t + 1) := by omega
  simp [hiff]

private lemma rSeq_two_mul_add_two (t : ℕ) : rSeq (2 * t + 2) = 0 := by
  unfold rSeq
  have hne : 2 * t + 2 + 1 ≠ 2 ^ Nat.log2 (2 * t + 2 + 1) := by
    intro heq
    have hge : 1 ≤ Nat.log2 (2 * t + 2 + 1) := by
      rw [Nat.le_log2 (by omega)]
      omega
    have heven : 2 ∣ 2 ^ Nat.log2 (2 * t + 2 + 1) := dvd_pow_self 2 (by omega)
    rw [← heq] at heven
    omega
  simp [hne]

private def cSeq (m : ℕ) : ZMod 2 :=
  match m with
  | 0 => 1
  | t + 1 => rSeq t

private def eSeq (m : ℕ) : ZMod 2 :=
  match m with
  | 0 => 1
  | 1 => 1
  | t + 2 => rSeq t

private def sSeq (m : ℕ) : ZMod 2 :=
  if m = 0 ∨ m = 1 ∨ m = 2 then 1
  else if m % 2 = 1 then 0
  else rSeq ((m - 4) / 2)

private lemma eSeq_eq_cSeq (m : ℕ) (hm : 1 ≤ m) : eSeq m = cSeq (m - 1) := by
  cases m with
  | zero => omega
  | succ t =>
    cases t with
    | zero => rfl
    | succ u => rfl

private lemma sSeq_two_mul (t : ℕ) : sSeq (2 * t) = eSeq t := by
  cases t with
  | zero => decide
  | succ u =>
    cases u with
    | zero => decide
    | succ v =>
      unfold sSeq eSeq
      have h1 : ¬(2 * (v + 2) = 0 ∨ 2 * (v + 2) = 1 ∨ 2 * (v + 2) = 2) := by omega
      have h2 : ¬(2 * (v + 2) % 2 = 1) := by omega
      have h3 : (2 * (v + 2) - 4) / 2 = v := by omega
      simp [h1, h2, h3]

private lemma sSeq_two_mul_add_one (t : ℕ) : sSeq (2 * t + 1) = if t = 0 then 1 else 0 := by
  cases t with
  | zero => decide
  | succ u =>
    unfold sSeq
    have h1 : ¬(2 * (u + 1) + 1 = 0 ∨ 2 * (u + 1) + 1 = 1 ∨ 2 * (u + 1) + 1 = 2) := by omega
    have h2 : (2 * (u + 1) + 1) % 2 = 1 := by omega
    simp [h1, h2]

private lemma eSeq_two_mul_add_one (t : ℕ) : eSeq (2 * t + 1) = cSeq t := by
  cases t with
  | zero => rfl
  | succ u =>
    have h : 2 * (u + 1) + 1 = (2 * u + 1) + 2 := by omega
    rw [h]
    change rSeq (2 * u + 1) = rSeq u
    exact rSeq_two_mul_add_one u

private lemma eSeq_two_mul_add_two (t : ℕ) : eSeq (2 * t + 2) = if t = 0 then 1 else 0 := by
  cases t with
  | zero => exact rSeq_zero
  | succ u =>
    change rSeq (2 * u + 2) = 0
    exact rSeq_two_mul_add_two u

private lemma cSeq_two_mul (t : ℕ) : cSeq (2 * t) = cSeq t := by
  cases t with
  | zero => rfl
  | succ u =>
    have h : 2 * (u + 1) = (2 * u + 1) + 1 := by omega
    rw [h]
    change rSeq (2 * u + 1) = rSeq u
    exact rSeq_two_mul_add_one u

private lemma cSeq_two_mul_add_one (t : ℕ) : cSeq (2 * t + 1) = if t = 0 then 1 else 0 := by
  cases t with
  | zero => exact rSeq_zero
  | succ u =>
    change rSeq (2 * u + 2) = 0
    exact rSeq_two_mul_add_two u

private lemma cSeq_two_mul_add_two (t : ℕ) : cSeq (2 * t + 2) = rSeq t := by
  change rSeq (2 * t + 1) = rSeq t
  exact rSeq_two_mul_add_one t

/-! Part 1: Power series reduction mod 2 -/

private lemma sum_range_symm_zmod2 (f : ℕ → ZMod 2) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), f k * f (m - k) = if m % 2 = 0 then f (m / 2) else 0 := by
  let S := Finset.range (m + 1)
  let Slt := S.filter (fun k => k < m - k)
  let Sgt := S.filter (fun k => m - k < k)
  let Seq := S.filter (fun k => k = m - k)
  have hpart : ∑ k ∈ S, f k * f (m - k) =
      (∑ k ∈ Slt, f k * f (m - k)) + (∑ k ∈ Sgt, f k * f (m - k)) + (∑ k ∈ Seq, f k * f (m - k)) := by
    have h1 : S = (Slt ∪ Sgt) ∪ Seq := by
      ext k
      simp only [S, Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      omega
    have hd1 : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Slt, Sgt, Finset.mem_filter] at h1 h2
      omega
    have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter] at h1 h2
      omega
    rw [h1, Finset.sum_union hd2, Finset.sum_union hd1]
  have hswap : ∑ k ∈ Sgt, f k * f (m - k) = ∑ k ∈ Slt, f k * f (m - k) := by
    refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S, Slt, Sgt, Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 h
      simp only [S, Sgt, Finset.mem_filter, Finset.mem_range] at hk1 hk2
      omega
    · intro k hk
      refine ⟨m - k, ?_, ?_⟩
      · simp only [S, Slt, Sgt, Finset.mem_filter, Finset.mem_range] at hk ⊢
        omega
      · simp only [S, Slt, Finset.mem_filter, Finset.mem_range] at hk
        omega
    · intro k hk
      simp only [S, Sgt, Finset.mem_filter, Finset.mem_range] at hk
      have hsub : m - (m - k) = k := by omega
      rw [hsub, mul_comm]
  rw [hpart, hswap, zmod2_add_self, zero_add]
  by_cases hm : m % 2 = 0
  · simp only [hm, ↓reduceIte]
    have hseq : Seq = {m / 2} := by
      ext k
      simp only [Seq, S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [hseq, Finset.sum_singleton]
    have hsub : m - m / 2 = m / 2 := by omega
    rw [hsub, zmod2_mul_self]
  · simp only [hm, ↓reduceIte]
    have hseq : Seq = ∅ := by
      ext k
      simp only [Seq, S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hseq, Finset.sum_empty]

private lemma rSeq_conv_cSeq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), rSeq (n - k) * cSeq k = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [rSeq_zero, cSeq]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, cSeq, mul_one]
    have hsum : ∑ k ∈ Finset.range (m + 1), rSeq (m + 1 - (k + 1)) * rSeq k =
        ∑ k ∈ Finset.range (m + 1), rSeq k * rSeq (m - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : m + 1 - (k + 1) = m - k := by omega
      rw [h1, mul_comm]
    rw [hsum, sum_range_symm_zmod2]
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hm : m = 2 * t := by omega
      rw [hm]
      have hmod : (2 * t) % 2 = 0 := by omega
      have hdiv : (2 * t) / 2 = t := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      rw [rSeq_two_mul_add_one, zmod2_add_self]
    · rw [ht]
      have hmod : ¬((2 * t + 1) % 2 = 0) := by omega
      simp only [hmod, ↓reduceIte, zero_add]
      have h2 : 2 * t + 1 + 1 = 2 * t + 2 := by omega
      rw [h2, rSeq_two_mul_add_two]

private lemma rSeq_PS_mul_inv :
    (PowerSeries.mk rSeq) * (PowerSeries.mk cSeq) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => rSeq a * cSeq b) n]
  have hrew : ∑ k ∈ Finset.range (n + 1), rSeq k * cSeq (n - k) =
      ∑ k ∈ Finset.range (n + 1), rSeq (n - k) * cSeq k := by
    rw [← Finset.sum_range_reflect (fun k => rSeq (n - k) * cSeq k) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : n + 1 - 1 - k = n - k := by omega
    have h2 : n - (n - k) = k := by omega
    rw [h1, h2]
  rw [hrew, rSeq_conv_cSeq]

private lemma coeff_subst_X_sq (P : PowerSeries (ZMod 2)) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries (ZMod 2)) P) =
      if m % 2 = 0 then PowerSeries.coeff (m / 2) P else 0 := by
  have hhas : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries (ZMod 2)) :=
    PowerSeries.HasSubst.X_pow (by norm_num)
  change MvPowerSeries.coeff (Finsupp.single () m) (PowerSeries.subst (PowerSeries.X ^ 2) P) = _
  rw [PowerSeries.coeff_subst hhas]
  have hpow : ∀ d : ℕ, MvPowerSeries.coeff (Finsupp.single () m)
      ((PowerSeries.X ^ 2 : PowerSeries (ZMod 2)) ^ d) = if m = 2 * d then 1 else 0 := by
    intro d
    rw [← pow_mul]
    change PowerSeries.coeff m (PowerSeries.X ^ (2 * d) : PowerSeries (ZMod 2)) = _
    rw [PowerSeries.coeff_X_pow]
  simp_rw [hpow, smul_eq_mul]
  by_cases hm : m % 2 = 0
  · simp only [hm, ↓reduceIte]
    rw [finsum_eq_single (a := m / 2)]
    · have h2 : m = 2 * (m / 2) := by omega
      rw [if_pos h2, mul_one]
    · intro d hd
      have hne : m ≠ 2 * d := by omega
      split_ifs with h
      · exact absurd h hne
      · exact mul_zero _
  · simp only [hm, ↓reduceIte]
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    have hne : m ≠ 2 * d := by omega
    split_ifs with h
    · exact absurd h hne
    · exact mul_zero _

private lemma coeff_series_mod2 (m : ℕ) :
    let rueppel : PowerSeries ℤ :=
      PowerSeries.mk fun k => if k + 1 = 2 ^ Nat.log2 (k + 1) then 1 else 0
    let reciprocalAtSquare : PowerSeries ℤ :=
      PowerSeries.subst (PowerSeries.X ^ 2) (PowerSeries.invOfUnit rueppel 1)
    let series : PowerSeries ℤ := 1 - PowerSeries.X + PowerSeries.X ^ 2 * reciprocalAtSquare
    ((PowerSeries.coeff m series : ℤ) : ZMod 2) = sSeq m := by
  intro rueppel reciprocalAtSquare series
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hRmap : PowerSeries.map φ rueppel = PowerSeries.mk rSeq := by
    ext k
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, rueppel, rSeq, φ]
    split_ifs <;> simp
  have hconst : PowerSeries.constantCoeff rueppel = ((1 : ℤˣ) : ℤ) := by
    simp only [rueppel, PowerSeries.constantCoeff_mk, Units.val_one]
    decide
  have hmul1 : rueppel * PowerSeries.invOfUnit rueppel 1 = 1 :=
    PowerSeries.mul_invOfUnit rueppel 1 hconst
  have hinvMap : PowerSeries.map φ (PowerSeries.invOfUnit rueppel 1) = PowerSeries.mk cSeq := by
    have h1 : PowerSeries.map φ rueppel * PowerSeries.map φ (PowerSeries.invOfUnit rueppel 1) = 1 := by
      rw [← map_mul, hmul1, map_one]
    rw [hRmap] at h1
    have h2 : PowerSeries.mk cSeq * (PowerSeries.mk rSeq * PowerSeries.map φ (PowerSeries.invOfUnit rueppel 1)) =
        PowerSeries.mk cSeq * 1 := congrArg (PowerSeries.mk cSeq * ·) h1
    rw [← mul_assoc, mul_comm (PowerSeries.mk cSeq) (PowerSeries.mk rSeq), rSeq_PS_mul_inv,
      one_mul, mul_one] at h2
    exact h2
  have hhas : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℤ) :=
    PowerSeries.HasSubst.X_pow (by norm_num)
  have hsubMap : PowerSeries.map φ reciprocalAtSquare =
      PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries (ZMod 2)) (PowerSeries.mk cSeq) := by
    change MvPowerSeries.map φ (PowerSeries.subst (PowerSeries.X ^ 2) (PowerSeries.invOfUnit rueppel 1)) = _
    rw [PowerSeries.map_subst hhas]
    have hX : MvPowerSeries.map φ (PowerSeries.X ^ 2 : PowerSeries ℤ) =
        (PowerSeries.X ^ 2 : PowerSeries (ZMod 2)) := by
      rw [map_pow]
      congr 1
      exact PowerSeries.map_X φ
    rw [hX, hinvMap]
  have hserMap : PowerSeries.map φ series =
      1 + PowerSeries.X + PowerSeries.X ^ 2 *
        PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries (ZMod 2)) (PowerSeries.mk cSeq) := by
    simp only [series, map_add, map_sub, map_one, map_mul, map_pow, PowerSeries.map_X, hsubMap]
    ext k
    simp only [map_add, map_sub, zmod2_sub_eq_add]
  have hcoeff : ((PowerSeries.coeff m series : ℤ) : ZMod 2) =
      PowerSeries.coeff m (PowerSeries.map φ series) := by
    rw [PowerSeries.coeff_map]; rfl
  rw [hcoeff, hserMap, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
  have hX2 : PowerSeries.coeff m (PowerSeries.X ^ 2 *
      PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries (ZMod 2)) (PowerSeries.mk cSeq)) =
      if 2 ≤ m then if (m - 2) % 2 = 0 then cSeq ((m - 2) / 2) else 0 else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hge : 2 ≤ m
    · simp only [hge, ↓reduceIte, coeff_subst_X_sq, PowerSeries.coeff_mk]
    · simp only [hge, ↓reduceIte]
  rw [hX2]
  match m with
  | 0 => decide
  | 1 => decide
  | 2 =>
    simp [sSeq, cSeq]
  | t + 3 =>
    have hne0 : t + 3 ≠ 0 := by omega
    have hne1 : t + 3 ≠ 1 := by omega
    have hge2 : 2 ≤ t + 3 := by omega
    simp only [hne0, hne1, hge2, ↓reduceIte, zero_add]
    rcases Nat.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
    · have ht : t = 2 * u := by omega
      rw [ht]
      have h1 : ¬((2 * u + 3 - 2) % 2 = 0) := by omega
      have h2 : ¬(2 * u + 3 = 0 ∨ 2 * u + 3 = 1 ∨ 2 * u + 3 = 2) := by omega
      have h3 : (2 * u + 3) % 2 = 1 := by omega
      simp [sSeq, h1, h2, h3]
    · rw [hu]
      have h1 : (2 * u + 1 + 3 - 2) % 2 = 0 := by omega
      have h2 : (2 * u + 1 + 3 - 2) / 2 = u + 1 := by omega
      have h3 : ¬(2 * u + 1 + 3 = 0 ∨ 2 * u + 1 + 3 = 1 ∨ 2 * u + 1 + 3 = 2) := by omega
      have h4 : ¬((2 * u + 1 + 3) % 2 = 1) := by omega
      have h5 : (2 * u + 1 + 3 - 4) / 2 = u := by omega
      simp [sSeq, h1, h2, h3, h4, h5, cSeq]

/-! Part 2: Matrix determinant helpers over ZMod 2 -/

private def evenOddEquiv (m : ℕ) : Fin ((m + 1) / 2) ⊕ Fin (m / 2) ≃ Fin m where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun k :=
    if h : k.val % 2 = 0 then
      Sum.inl ⟨k.val / 2, by omega⟩
    else
      Sum.inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      have h : (2 * i.val) % 2 = 0 := by omega
      simp only [h, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]
      omega
    | inr j =>
      have h : ¬((2 * j.val + 1) % 2 = 0) := by omega
      simp only [h, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv k := by
    by_cases h : k.val % 2 = 0
    · simp only [h, ↓reduceDIte, Fin.ext_iff]
      omega
    · simp only [h, ↓reduceDIte, Fin.ext_iff]
      omega

private def evenOddEven (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  (Equiv.sumCongr (finCongr (by omega)) (finCongr (by omega))).trans (evenOddEquiv (2 * k))

private def evenOddOdd (k : ℕ) : Fin (k + 1) ⊕ Fin k ≃ Fin (2 * k + 1) :=
  (Equiv.sumCongr (finCongr (by omega)) (finCongr (by omega))).trans (evenOddEquiv (2 * k + 1))

private lemma det_submatrix_perm_col_zmod2 {α : Type*} [DecidableEq α] [Fintype α]
    (M : Matrix α α (ZMod 2)) (p : Equiv.Perm α) :
    (M.submatrix id p).det = M.det := by
  rw [Matrix.det_permute' p M]
  have hsign : (Equiv.Perm.sign p : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h, zmod2_neg_one]
  rw [hsign, one_mul]

private lemma det_submatrix_perm_row_zmod2 {α : Type*} [DecidableEq α] [Fintype α]
    (M : Matrix α α (ZMod 2)) (p : Equiv.Perm α) :
    (M.submatrix p id).det = M.det := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
  change (M.transpose.submatrix id p).det = _
  rw [det_submatrix_perm_col_zmod2, Matrix.det_transpose]

private lemma det_fromBlocks_antiDiag_sq {k : ℕ}
    (B C : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) (ZMod 2)) B C 0).det = B.det * C.det := by
  let e : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
  rw [← det_submatrix_perm_col_zmod2 _ e]
  have h1 : (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) (ZMod 2)) B C 0).submatrix id e =
      Matrix.fromBlocks B 0 0 C := by
    ext x y
    cases x <;> cases y <;> simp [e]
  rw [h1, Matrix.det_fromBlocks_zero₁₂]

private lemma det_fromBlocks_antiDiag_rect {k : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin k) (ZMod 2))
    (C : Matrix (Fin k) (Fin (k + 1)) (ZMod 2)) :
    (Matrix.fromBlocks (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)) B C 0).det = 0 := by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  suffices h : ∃ i : Fin (k + 1), ∃ j : Fin (k + 1), σ (Sum.inl i) = Sum.inl j by
    rcases h with ⟨i, j, hij⟩
    have h0 : (Matrix.fromBlocks (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)) B C 0)
        (σ (Sum.inl i)) (Sum.inl i) = 0 := by
      rw [hij]; simp
    have hprod : ∏ x : Fin (k + 1) ⊕ Fin k,
        (Matrix.fromBlocks (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)) B C 0) (σ x) x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) h0
    rw [hprod, smul_zero]
  by_contra hall
  push_neg at hall
  have hExists : ∀ i : Fin (k + 1), ∃ j : Fin k, σ (Sum.inl i) = Sum.inr j := by
    intro i
    cases h : σ (Sum.inl i) with
    | inl j => exact False.elim (hall i j h)
    | inr j => exact ⟨j, rfl⟩
  choose f hf using hExists
  have hinj : Function.Injective f := by
    intro i1 i2 heq
    have hσ : σ (Sum.inl i1) = σ (Sum.inl i2) := by rw [hf i1, hf i2, heq]
    exact Sum.inl.inj (σ.injective hσ)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

private lemma det_flip_00 {m : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2))
    (h00 : A 0 0 = B 0 0 + 1)
    (hrest : ∀ i j : Fin (m + 1), ¬(i = 0 ∧ j = 0) → A i j = B i j) :
    A.det = B.det + (B.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero A, Matrix.det_succ_row_zero B]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0sub : A.submatrix Fin.succ (Fin.succAbove 0) = B.submatrix Fin.succ Fin.succ := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
    exact hrest i.succ j.succ (by simp)
  have h0subB : B.submatrix Fin.succ (Fin.succAbove 0) = B.submatrix Fin.succ Fin.succ := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
  have htail : ∀ j : Fin m,
      (-1 : ZMod 2) ^ (j.succ : ℕ) * A 0 j.succ * (A.submatrix Fin.succ j.succ.succAbove).det =
      (-1 : ZMod 2) ^ (j.succ : ℕ) * B 0 j.succ * (B.submatrix Fin.succ j.succ.succAbove).det := by
    intro j
    have hA0 : A 0 j.succ = B 0 j.succ := hrest 0 j.succ (by simp)
    have hsub : A.submatrix Fin.succ j.succ.succAbove = B.submatrix Fin.succ j.succ.succAbove := by
      ext i k
      simp only [Matrix.submatrix_apply]
      exact hrest i.succ (j.succ.succAbove k) (by simp)
    rw [hA0, hsub]
  simp only [Fin.val_zero, pow_zero, one_mul, h0sub, h0subB, h00, add_mul]
  rw [Finset.sum_congr rfl fun j _ => htail j]
  ring

private def E00 {p q : ℕ} : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2) :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private lemma det_fromBlocks_E00 {p q : ℕ}
    (A : Matrix (Fin (p + 1)) (Fin (p + 1)) (ZMod 2))
    (B : Matrix (Fin (q + 1)) (Fin (q + 1)) (ZMod 2)) :
    (Matrix.fromBlocks A (E00 : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2))
        (E00 : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2)).transpose B).det =
      A.det * B.det +
        (A.submatrix Fin.succ Fin.succ).det * (B.submatrix Fin.succ Fin.succ).det := by
  let M := Matrix.fromBlocks A (E00 : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2))
    (E00 : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2)).transpose B
  let M1 := Matrix.fromBlocks A (0 : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2))
    (E00 : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2)).transpose B
  let r0 : Fin (p + 1) ⊕ Fin (q + 1) → ZMod 2 := fun y =>
    if y = Sum.inr 0 then 1 else 0
  let M2 := M1.updateRow (Sum.inl 0) r0
  have hM : M = M1.updateRow (Sum.inl 0) (M1 (Sum.inl 0) + r0) := by
    ext x y
    by_cases hx : x = Sum.inl 0
    · subst hx
      cases y with
      | inl j => simp [M, M1, r0, E00]
      | inr j =>
        by_cases hj : j = 0
        · subst hj; simp [M, M1, r0, E00]
        · simp [M, M1, r0, E00, hj]
    · simp only [Matrix.updateRow_ne hx]
      cases x with
      | inl i =>
        cases y with
        | inl j => rfl
        | inr j =>
          have hi : i ≠ 0 := fun h => hx (congrArg Sum.inl h)
          simp [M, M1, E00, hi]
      | inr i =>
        cases y <;> rfl
  have hsplit : M.det = M1.det + M2.det := by
    rw [hM, Matrix.det_updateRow_add]
    have hM1self : M1.updateRow (Sum.inl 0) (M1 (Sum.inl 0)) = M1 := by
      ext x y
      by_cases hx : x = Sum.inl 0
      · subst hx; simp
      · simp [Matrix.updateRow_ne hx]
    rw [hM1self]
  rw [hsplit, Matrix.det_fromBlocks_zero₁₂]
  congr 1
  let sw : Equiv.Perm (Fin (p + 1) ⊕ Fin (q + 1)) := Equiv.swap (Sum.inl 0) (Sum.inr 0)
  rw [← det_submatrix_perm_row_zmod2 M2 sw]
  let e : (Fin (p + 1) ⊕ Fin q) ⊕ Unit ≃ Fin (p + 1) ⊕ Fin (q + 1) :=
    { toFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl i
        | Sum.inl (Sum.inr j) => Sum.inr j.succ
        | Sum.inr () => Sum.inr 0
      invFun := fun
        | Sum.inl i => Sum.inl (Sum.inl i)
        | Sum.inr j => Fin.cases (Sum.inr ()) (fun j' => Sum.inl (Sum.inr j')) j
      left_inv := fun x => by rcases x with (i | j) | ⟨⟩ <;> simp
      right_inv := fun x => by
        rcases x with i | j
        · rfl
        · refine Fin.cases ?_ ?_ j <;> simp }
  rw [← Matrix.det_submatrix_equiv_self e]
  let N := (M2.submatrix sw id).submatrix e e
  have hNblock : N = Matrix.fromBlocks
      (Matrix.fromBlocks (A.updateRow 0 (fun j => if j = 0 then 1 else 0))
        (Matrix.of fun i j => if i = 0 then B 0 j.succ else 0)
        (0 : Matrix (Fin q) (Fin (p + 1)) (ZMod 2))
        (B.submatrix Fin.succ Fin.succ))
      (Matrix.of fun x _ => match x with
        | Sum.inl i => if i = 0 then B 0 0 else 0
        | Sum.inr j => B j.succ 0)
      (0 : Matrix Unit (Fin (p + 1) ⊕ Fin q) (ZMod 2))
      (1 : Matrix Unit Unit (ZMod 2)) := by
    ext x y
    rcases x with (i | i) | ⟨⟩ <;> rcases y with (j | j) | ⟨⟩
    · by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; simp [N, e, sw, M2, M1, E00]
        · simp [N, e, sw, M2, M1, E00, hj]
      · have h1 : (Sum.inl i : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inl 0 := by simp [hi]
        have h2 : (Sum.inl i : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inr 0 := by simp
        simp [N, e, sw, M2, M1, hi, Equiv.swap_apply_of_ne_of_ne h1 h2, Matrix.updateRow_ne]
    · by_cases hi : i = 0
      · subst hi; simp [N, e, sw, M2, M1]
      · have h1 : (Sum.inl i : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inl 0 := by simp [hi]
        have h2 : (Sum.inl i : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inr 0 := by simp
        simp [N, e, sw, M2, M1, hi, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · by_cases hi : i = 0
      · subst hi; simp [N, e, sw, M2, M1]
      · have h1 : (Sum.inl i : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inl 0 := by simp [hi]
        have h2 : (Sum.inl i : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inr 0 := by simp
        simp [N, e, sw, M2, M1, hi, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · have h1 : (Sum.inr i.succ : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inl 0 := by simp
      have h2 : (Sum.inr i.succ : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inr 0 := by simp
      simp [N, e, sw, M2, M1, E00, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · have h1 : (Sum.inr i.succ : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inl 0 := by simp
      have h2 : (Sum.inr i.succ : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inr 0 := by simp
      simp [N, e, sw, M2, M1, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · have h1 : (Sum.inr i.succ : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inl 0 := by simp
      have h2 : (Sum.inr i.succ : Fin (p + 1) ⊕ Fin (q + 1)) ≠ Sum.inr 0 := by simp
      simp [N, e, sw, M2, M1, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · simp [N, e, sw, M2, r0]
    · simp [N, e, sw, M2, r0]
    · simp [N, e, sw, M2, r0]
  change N.det = _
  rw [hNblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    Matrix.det_fromBlocks_zero₂₁]
  congr 1
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : (A.updateRow 0 (fun j => if j = 0 then 1 else 0)).submatrix Fin.succ (Fin.succAbove 0) =
      A.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [Fin.succAbove_zero, Matrix.updateRow_ne]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.updateRow_self, ↓reduceIte, hsub,
    Fin.succ_ne_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-! Part 3: Hankel determinant ladder over ZMod 2 -/

private def Mh (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => rSeq (i.val + j.val)

private def MH (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => rSeq (i.val + j.val + 1)

private def Mh2 (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => rSeq (i.val + j.val + 2)

private def MH3 (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => rSeq (i.val + j.val + 3)

private def Cmat (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => cSeq (i.val + j.val)

private def Bmat (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => eSeq (i.val + j.val + 1)

private def Amat (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => eSeq (i.val + j.val)

private def Smat (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => sSeq (i.val + j.val)

private lemma det_MH_even (k : ℕ) : (MH (2 * k)).det = (Mh k).det * (MH k).det := by
  have heq : (MH (2 * k)).submatrix (evenOddEven k) (evenOddEven k) =
      Matrix.fromBlocks (Mh k) 0 0 (MH k) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          MH, Mh, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
        have h : 2 * i.val + 2 * j.val + 1 = 2 * (i.val + j.val) + 1 := by omega
        rw [h, rSeq_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          MH, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have h : 2 * i.val + (2 * j.val + 1) + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h, rSeq_two_mul_add_two]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          MH, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have h : (2 * i.val + 1) + 2 * j.val + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h, rSeq_two_mul_add_two]
      | inr j =>
        simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          MH, Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
        have h : (2 * i.val + 1) + (2 * j.val + 1) + 1 = 2 * (i.val + j.val + 1) + 1 := by omega
        rw [h, rSeq_two_mul_add_one]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEven k), heq, Matrix.det_fromBlocks_zero₁₂]

private lemma det_MH_odd (k : ℕ) : (MH (2 * k + 1)).det = (Mh (k + 1)).det * (MH k).det := by
  have heq : (MH (2 * k + 1)).submatrix (evenOddOdd k) (evenOddOdd k) =
      Matrix.fromBlocks (Mh (k + 1)) 0 0 (MH k) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          MH, Mh, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
        have h : 2 * i.val + 2 * j.val + 1 = 2 * (i.val + j.val) + 1 := by omega
        rw [h, rSeq_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          MH, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have h : 2 * i.val + (2 * j.val + 1) + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h, rSeq_two_mul_add_two]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          MH, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have h : (2 * i.val + 1) + 2 * j.val + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h, rSeq_two_mul_add_two]
      | inr j =>
        simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          MH, Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
        have h : (2 * i.val + 1) + (2 * j.val + 1) + 1 = 2 * (i.val + j.val + 1) + 1 := by omega
        rw [h, rSeq_two_mul_add_one]
  rw [← Matrix.det_submatrix_equiv_self (evenOddOdd k), heq, Matrix.det_fromBlocks_zero₁₂]

private lemma det_Mh_even (k : ℕ) : (Mh (2 * k)).det = (Mh k).det * (Mh k).det := by
  let D : Matrix (Fin k) (Fin k) (ZMod 2) :=
    Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0
  have heq : (Mh (2 * k)).submatrix (evenOddEven k) (evenOddEven k) =
      Matrix.fromBlocks D (Mh k) (Mh k) 0 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Mh, D, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
        by_cases hij : i.val = 0 ∧ j.val = 0
        · simp [hij.1, hij.2, rSeq_zero]
        · simp only [hij, ↓reduceIte]
          have hpos : 1 ≤ i.val + j.val := by omega
          have h : 2 * i.val + 2 * j.val = 2 * (i.val + j.val - 1) + 2 := by omega
          rw [h, rSeq_two_mul_add_two]
      | inr j =>
        simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Mh, Matrix.of_apply, Matrix.fromBlocks_apply₁₂]
        have h : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
        rw [h, rSeq_two_mul_add_one]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Mh, Matrix.of_apply, Matrix.fromBlocks_apply₂₁]
        have h : (2 * i.val + 1) + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
        rw [h, rSeq_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Mh, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        have h : (2 * i.val + 1) + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
        rw [h, rSeq_two_mul_add_two]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEven k), heq]
  let e : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
  rw [← det_submatrix_perm_col_zmod2 _ e]
  have hblk : (Matrix.fromBlocks D (Mh k) (Mh k) 0).submatrix id e =
      Matrix.fromBlocks (Mh k) D 0 (Mh k) := by
    ext x y
    cases x <;> cases y <;> simp [e]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁]

private lemma det_Mh_odd (k : ℕ) : (Mh (2 * k + 1)).det = (MH k).det * (MH k).det := by
  have heq : (Mh (2 * k + 1)).submatrix (evenOddOdd k) (evenOddOdd k) =
      Matrix.fromBlocks (Matrix.of fun i j : Fin (k + 1) => if i = 0 ∧ j = 0 then (1 : ZMod 2) else 0)
        (Matrix.of fun i (j : Fin k) => rSeq (i.val + j.val))
        (Matrix.of fun (i : Fin k) j => rSeq (i.val + j.val))
        0 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Mh, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
        by_cases hij : i = 0 ∧ j = 0
        · rcases hij with ⟨rfl, rfl⟩
          simp [rSeq_zero]
        · simp only [hij, ↓reduceIte]
          have hpos : 1 ≤ i.val + j.val := by
            by_contra h0
            have hi0 : i.val = 0 := by omega
            have hj0 : j.val = 0 := by omega
            exact hij ⟨Fin.ext hi0, Fin.ext hj0⟩
          have h : 2 * i.val + 2 * j.val = 2 * (i.val + j.val - 1) + 2 := by omega
          rw [h, rSeq_two_mul_add_two]
      | inr j =>
        simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Mh, Matrix.of_apply, Matrix.fromBlocks_apply₁₂]
        have h : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
        rw [h, rSeq_two_mul_add_one]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Mh, Matrix.of_apply, Matrix.fromBlocks_apply₂₁]
        have h : (2 * i.val + 1) + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
        rw [h, rSeq_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Mh, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        have h : (2 * i.val + 1) + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
        rw [h, rSeq_two_mul_add_two]
  rw [← Matrix.det_submatrix_equiv_self (evenOddOdd k), heq]
  let e : Unit ⊕ (Fin k ⊕ Fin k) ≃ Fin (k + 1) ⊕ Fin k :=
    { toFun := fun
        | Sum.inl () => Sum.inl 0
        | Sum.inr (Sum.inl i) => Sum.inl i.succ
        | Sum.inr (Sum.inr j) => Sum.inr j
      invFun := fun
        | Sum.inl i => Fin.cases (Sum.inl ()) (fun i' => Sum.inr (Sum.inl i')) i
        | Sum.inr j => Sum.inr (Sum.inr j)
      left_inv := fun x => by rcases x with ⟨⟩ | (i | j) <;> simp
      right_inv := fun x => by
        rcases x with i | j
        · refine Fin.cases ?_ ?_ i <;> simp
        · rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  let eRow : (Fin k ⊕ Unit) ⊕ Fin k ≃ Unit ⊕ (Fin k ⊕ Fin k) :=
    { toFun := fun
        | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl i)
        | Sum.inl (Sum.inr ()) => Sum.inl ()
        | Sum.inr j => Sum.inr (Sum.inr j)
      invFun := fun
        | Sum.inl () => Sum.inl (Sum.inr ())
        | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inr (Sum.inr j) => Sum.inr j
      left_inv := fun x => by rcases x with (i | ⟨⟩) | j <;> rfl
      right_inv := fun x => by rcases x with ⟨⟩ | (i | j) <;> rfl }
  let eCol : (Fin k ⊕ Unit) ⊕ Fin k ≃ Unit ⊕ (Fin k ⊕ Fin k) :=
    { toFun := fun
        | Sum.inl (Sum.inl i) => Sum.inr (Sum.inr i)
        | Sum.inl (Sum.inr ()) => Sum.inl ()
        | Sum.inr j => Sum.inr (Sum.inl j)
      invFun := fun
        | Sum.inl () => Sum.inl (Sum.inr ())
        | Sum.inr (Sum.inl j) => Sum.inr j
        | Sum.inr (Sum.inr i) => Sum.inl (Sum.inl i)
      left_inv := fun x => by rcases x with (i | ⟨⟩) | j <;> rfl
      right_inv := fun x => by rcases x with ⟨⟩ | (i | j) <;> rfl }
  let M0 := (Matrix.fromBlocks
    (Matrix.of fun i j : Fin (k + 1) => if i = 0 ∧ j = 0 then (1 : ZMod 2) else 0)
    (Matrix.of fun i (j : Fin k) => rSeq (i.val + j.val))
    (Matrix.of fun (i : Fin k) j => rSeq (i.val + j.val))
    0).submatrix e e
  change M0.det = _
  have hre : M0.det = (M0.submatrix eRow eCol).det := by
    let p : Equiv.Perm ((Fin k ⊕ Unit) ⊕ Fin k) := eCol.trans eRow.symm
    have h1 : M0.submatrix eRow eCol = (M0.submatrix eRow eRow).submatrix id p := by
      ext x y
      simp only [Matrix.submatrix_apply, id_eq, p, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [h1, det_submatrix_perm_col_zmod2]
    exact (Matrix.det_submatrix_equiv_self eRow M0).symm
  rw [hre]
  have hblk : M0.submatrix eRow eCol = Matrix.fromBlocks
      (Matrix.fromBlocks (MH k) 0 (Matrix.of fun _ j => rSeq j.val) (1 : Matrix Unit Unit (ZMod 2)))
      0
      (Matrix.of fun i x => match x with | Sum.inl _ => 0 | Sum.inr () => rSeq i.val)
      (MH k) := by
    ext x y
    rcases x with (i | ⟨⟩) | i <;> rcases y with (j | ⟨⟩) | j
    · simp only [Matrix.submatrix_apply, M0, e, eRow, eCol, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, MH, Matrix.of_apply, Fin.val_succ]
      have : i.val + 1 + j.val = i.val + j.val + 1 := by omega
      rw [this]
    · simp [M0, e, eRow, eCol]
    · simp [M0, e, eRow, eCol]
    · simp [M0, e, eRow, eCol]
    · simp [M0, e, eRow, eCol]
    · simp [M0, e, eRow, eCol]
    · simp [M0, e, eRow, eCol]
    · simp [M0, e, eRow, eCol]
    · simp only [Matrix.submatrix_apply, M0, e, eRow, eCol, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, MH, Matrix.of_apply, Fin.val_succ]
      have : i.val + (j.val + 1) = i.val + j.val + 1 := by omega
      rw [this]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

private lemma det_Mh_and_MH (m : ℕ) : (Mh m).det = 1 ∧ (MH m).det = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [Mh, MH]
    | 1 =>
      constructor
      · simp [Mh, rSeq_zero]
      · simp [MH, rSeq_one]
    | n + 2 =>
      rcases Nat.even_or_odd (n + 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hm : n + 2 = 2 * k := by omega
        rw [hm]
        have ⟨hh, hH⟩ := ih k (by omega)
        rw [det_Mh_even, det_MH_even, hh, hH, mul_one]
        exact ⟨rfl, rfl⟩
      · have hm : n + 2 = 2 * k + 1 := by omega
        rw [hm]
        have ⟨_, hH⟩ := ih k (by omega)
        have ⟨hh1, _⟩ := ih (k + 1) (by omega)
        rw [det_Mh_odd, det_MH_odd, hH, hh1, mul_one]
        exact ⟨rfl, rfl⟩

private lemma det_Mh (m : ℕ) : (Mh m).det = 1 := (det_Mh_and_MH m).1
private lemma det_MH (m : ℕ) : (MH m).det = 1 := (det_Mh_and_MH m).2

private lemma det_Mh2 (m : ℕ) : (Mh2 m).det = if m % 2 = 0 then 1 else 0 := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : m = 2 * k := by omega
    rw [hm]
    simp only [Nat.mul_mod_right, ↓reduceIte]
    have heq : (Mh2 (2 * k)).submatrix (evenOddEven k) (evenOddEven k) =
        Matrix.fromBlocks 0 (MH k) (MH k) 0 := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inl, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Mh2, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
          have h : 2 * i.val + 2 * j.val + 2 = 2 * (i.val + j.val) + 2 := by omega
          rw [h, rSeq_two_mul_add_two]
        | inr j =>
          simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Mh2, MH, Matrix.of_apply, Matrix.fromBlocks_apply₁₂]
          have h : 2 * i.val + (2 * j.val + 1) + 2 = 2 * (i.val + j.val + 1) + 1 := by omega
          rw [h, rSeq_two_mul_add_one]
      | inr i =>
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Mh2, MH, Matrix.of_apply, Matrix.fromBlocks_apply₂₁]
          have h : (2 * i.val + 1) + 2 * j.val + 2 = 2 * (i.val + j.val + 1) + 1 := by omega
          rw [h, rSeq_two_mul_add_one]
        | inr j =>
          simp only [Matrix.submatrix_apply, evenOddEven, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Mh2, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
          have h : (2 * i.val + 1) + (2 * j.val + 1) + 2 = 2 * (i.val + j.val + 1) + 2 := by omega
          rw [h, rSeq_two_mul_add_two]
    rw [← Matrix.det_submatrix_equiv_self (evenOddEven k), heq,
      det_fromBlocks_antiDiag_sq, det_MH, mul_one]
  · rw [hk]
    have hodd : ¬((2 * k + 1) % 2 = 0) := by omega
    simp only [hodd, ↓reduceIte]
    have heq : (Mh2 (2 * k + 1)).submatrix (evenOddOdd k) (evenOddOdd k) =
        Matrix.fromBlocks 0
          (Matrix.of fun (i : Fin (k + 1)) (j : Fin k) => rSeq (i.val + j.val + 1))
          (Matrix.of fun (i : Fin k) (j : Fin (k + 1)) => rSeq (i.val + j.val + 1))
          0 := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inl, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Mh2, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
          have h : 2 * i.val + 2 * j.val + 2 = 2 * (i.val + j.val) + 2 := by omega
          rw [h, rSeq_two_mul_add_two]
        | inr j =>
          simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Mh2, Matrix.of_apply, Matrix.fromBlocks_apply₁₂]
          have h : 2 * i.val + (2 * j.val + 1) + 2 = 2 * (i.val + j.val + 1) + 1 := by omega
          rw [h, rSeq_two_mul_add_one]
      | inr i =>
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Mh2, Matrix.of_apply, Matrix.fromBlocks_apply₂₁]
          have h : (2 * i.val + 1) + 2 * j.val + 2 = 2 * (i.val + j.val + 1) + 1 := by omega
          rw [h, rSeq_two_mul_add_one]
        | inr j =>
          simp only [Matrix.submatrix_apply, evenOddOdd, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Mh2, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
          have h : (2 * i.val + 1) + (2 * j.val + 1) + 2 = 2 * (i.val + j.val + 1) + 2 := by omega
          rw [h, rSeq_two_mul_add_two]
    rw [← Matrix.det_submatrix_equiv_self (evenOddOdd k), heq]
    exact det_fromBlocks_antiDiag_rect _ _

private lemma det_MH3 (m : ℕ) : (MH3 m).det = if (m / 2) % 2 = 0 then 1 else 0 := by
  have heq : (MH3 m).submatrix (evenOddEquiv m) (evenOddEquiv m) =
      Matrix.fromBlocks (MH ((m + 1) / 2)) 0 0 (Mh2 (m / 2)) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, evenOddEquiv, Equiv.coe_fn_mk, MH3, MH,
          Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
        have h : 2 * i.val + 2 * j.val + 3 = 2 * (i.val + j.val + 1) + 1 := by omega
        rw [h, rSeq_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, evenOddEquiv, Equiv.coe_fn_mk, MH3,
          Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have h : 2 * i.val + (2 * j.val + 1) + 3 = 2 * (i.val + j.val + 1) + 2 := by omega
        rw [h, rSeq_two_mul_add_two]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, evenOddEquiv, Equiv.coe_fn_mk, MH3,
          Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have h : (2 * i.val + 1) + 2 * j.val + 3 = 2 * (i.val + j.val + 1) + 2 := by omega
        rw [h, rSeq_two_mul_add_two]
      | inr j =>
        simp only [Matrix.submatrix_apply, evenOddEquiv, Equiv.coe_fn_mk, MH3, Mh2,
          Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
        have h : (2 * i.val + 1) + (2 * j.val + 1) + 3 = 2 * (i.val + j.val + 2) + 1 := by omega
        rw [h, rSeq_two_mul_add_one]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquiv m), heq,
    Matrix.det_fromBlocks_zero₁₂, det_MH, one_mul, det_Mh2]

private lemma det_Cmat_step (m : ℕ) (hm : 2 ≤ m) :
    (Cmat m).det = (Cmat ((m + 1) / 2)).det + (if (m / 2) % 2 = 1 then 1 else 0) := by
  obtain ⟨p, hp'⟩ : ∃ p, (m + 1) / 2 = p + 1 := ⟨(m + 1) / 2 - 1, by omega⟩
  obtain ⟨q, hq'⟩ : ∃ q, m / 2 = q + 1 := ⟨m / 2 - 1, by omega⟩
  let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ Fin m :=
    (Equiv.sumCongr (finCongr hp'.symm) (finCongr hq'.symm)).trans (evenOddEquiv m)
  have heq : (Cmat m).submatrix e e =
      Matrix.fromBlocks (Cmat (p + 1)) (E00 : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2))
        (E00 : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2)).transpose (Mh (q + 1)) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Cmat, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
        have h : 2 * i.val + 2 * j.val = 2 * (i.val + j.val) := by omega
        rw [h, cSeq_two_mul]
      | inr j =>
        simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Cmat, E00, Matrix.of_apply, Matrix.fromBlocks_apply₁₂]
        have h : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
        rw [h, cSeq_two_mul_add_one]
        have hiff : i.val + j.val = 0 ↔ i = 0 ∧ j = 0 := by
          constructor
          · intro h0
            have hi0 : i.val = 0 := by omega
            have hj0 : j.val = 0 := by omega
            exact ⟨Fin.ext hi0, Fin.ext hj0⟩
          · rintro ⟨rfl, rfl⟩; rfl
        simp [hiff]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Cmat, E00, Matrix.transpose_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₁]
        have h : (2 * i.val + 1) + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
        rw [h, cSeq_two_mul_add_one]
        have hiff : i.val + j.val = 0 ↔ j = 0 ∧ i = 0 := by
          constructor
          · intro h0
            have hi0 : i.val = 0 := by omega
            have hj0 : j.val = 0 := by omega
            exact ⟨Fin.ext hj0, Fin.ext hi0⟩
          · rintro ⟨rfl, rfl⟩; rfl
        rw [if_congr hiff rfl rfl]
      | inr j =>
        simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
          Cmat, Mh, Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
        have h : (2 * i.val + 1) + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
        rw [h, cSeq_two_mul_add_two]
  rw [← Matrix.det_submatrix_equiv_self e, heq, det_fromBlocks_E00, det_Mh, mul_one]
  have hCsub : (Cmat (p + 1)).submatrix Fin.succ Fin.succ = MH p := by
    ext i j
    simp only [Matrix.submatrix_apply, Cmat, MH, Matrix.of_apply, Fin.val_succ]
    have h : i.val + 1 + (j.val + 1) = (i.val + j.val + 1) + 1 := by omega
    rw [h]; rfl
  have hMsub : (Mh (q + 1)).submatrix Fin.succ Fin.succ = Mh2 q := by
    ext i j
    simp only [Matrix.submatrix_apply, Mh, Mh2, Matrix.of_apply, Fin.val_succ]
    have h : i.val + 1 + (j.val + 1) = i.val + j.val + 2 := by omega
    rw [h]
  rw [hCsub, hMsub, det_MH, one_mul, det_Mh2, hp']
  congr 1
  have hiff : q % 2 = 0 ↔ m / 2 % 2 = 1 := by omega
  simp [hiff]

private lemma det_Cmat (m : ℕ) : (Cmat m).det = if m = 0 ∨ m % 2 = 1 then 1 else 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [Cmat]
    | 1 => simp [Cmat, cSeq]
    | n + 2 =>
      rw [det_Cmat_step (n + 2) (by omega)]
      have hlt : (n + 2 + 1) / 2 < n + 2 := by omega
      rw [ih _ hlt]
      rcases Nat.even_or_odd (n + 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : (n + 2 + 1) / 2 = k := by omega
        have h2 : (n + 2) / 2 = k := by omega
        have h3 : ¬(n + 2 = 0 ∨ (n + 2) % 2 = 1) := by omega
        rw [h1, h2]
        simp only [h3, ↓reduceIte]
        have hkpos : k ≠ 0 := by omega
        rcases Nat.mod_two_eq_zero_or_one k with hke | hko
        · simp [hkpos, hke]
        · simp [hkpos, hko, zmod2_add_self]
      · have h1 : (n + 2 + 1) / 2 = k + 1 := by omega
        have h2 : (n + 2) / 2 = k := by omega
        have h3 : n + 2 = 0 ∨ (n + 2) % 2 = 1 := Or.inr (by omega)
        rw [h1, h2]
        simp only [h3, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one k with hke | hko
        · have hk1 : (k + 1) % 2 = 1 := by omega
          simp [hke, hk1]
        · have hk1 : ¬((k + 1) % 2 = 1) := by omega
          simp [hko, hk1]

private lemma det_Bmat (m : ℕ) : (Bmat m).det = if m = 0 ∨ m % 2 = 1 then 1 else 0 := by
  match m with
  | 0 => simp [Bmat]
  | 1 => simp [Bmat, eSeq]
  | n + 2 =>
    have hB : (Bmat (n + 2)).submatrix (evenOddEquiv (n + 2)) (evenOddEquiv (n + 2)) =
        (Cmat (n + 2)).submatrix (evenOddEquiv (n + 2)) (evenOddEquiv (n + 2)) := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, evenOddEquiv, Equiv.coe_fn_mk, Bmat, Cmat,
            Matrix.of_apply]
          have h1 : 2 * i.val + 2 * j.val + 1 = 2 * (i.val + j.val) + 1 := by omega
          have h2 : 2 * i.val + 2 * j.val = 2 * (i.val + j.val) := by omega
          rw [h1, h2, eSeq_two_mul_add_one, cSeq_two_mul]
        | inr j =>
          simp only [Matrix.submatrix_apply, evenOddEquiv, Equiv.coe_fn_mk, Bmat, Cmat,
            Matrix.of_apply]
          have h1 : 2 * i.val + (2 * j.val + 1) + 1 = 2 * (i.val + j.val) + 2 := by omega
          have h2 : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
          rw [h1, h2, eSeq_two_mul_add_two, cSeq_two_mul_add_one]
      | inr i =>
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, evenOddEquiv, Equiv.coe_fn_mk, Bmat, Cmat,
            Matrix.of_apply]
          have h1 : (2 * i.val + 1) + 2 * j.val + 1 = 2 * (i.val + j.val) + 2 := by omega
          have h2 : (2 * i.val + 1) + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
          rw [h1, h2, eSeq_two_mul_add_two, cSeq_two_mul_add_one]
        | inr j =>
          simp only [Matrix.submatrix_apply, evenOddEquiv, Equiv.coe_fn_mk, Bmat, Cmat,
            Matrix.of_apply]
          have h1 : (2 * i.val + 1) + (2 * j.val + 1) + 1 = 2 * (i.val + j.val + 1) + 1 := by omega
          have h2 : (2 * i.val + 1) + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
          rw [h1, h2, eSeq_two_mul_add_one, cSeq_two_mul_add_two]
          rfl
    rw [← Matrix.det_submatrix_equiv_self (evenOddEquiv (n + 2)), hB,
      Matrix.det_submatrix_equiv_self, det_Cmat]

/-! Part 4: Unitriangular congruence for Amat -/

private def Ssum (i j : ℕ) : ZMod 2 :=
  ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
    if a = 0 ∧ b = 0 then 0 else rSeq (i - a) * rSeq (j - b) * cSeq (a + b - 1)

private def Qval (i j : ℕ) : ZMod 2 :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
  else if 2 ≤ i ∧ 2 ≤ j then rSeq (i + j - 1)
  else 0

private lemma rSeq_conv_cSeq_symm (k : ℕ) :
    ∑ v ∈ Finset.range (k + 1), rSeq v * cSeq (k - v) = if k = 0 then 1 else 0 := by
  have hrew : ∑ v ∈ Finset.range (k + 1), rSeq v * cSeq (k - v) =
      ∑ v ∈ Finset.range (k + 1), rSeq (k - v) * cSeq v := by
    rw [← Finset.sum_range_reflect (fun v => rSeq (k - v) * cSeq v) (k + 1)]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvk : v ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have h1 : k + 1 - 1 - v = k - v := by omega
    have h2 : k - (k - v) = v := by omega
    rw [h1, h2]
  rw [hrew, rSeq_conv_cSeq]

private lemma Ssum_zero_left (j : ℕ) : Ssum 0 j = if j = 1 then 1 else 0 := by
  unfold Ssum
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, rSeq_zero, one_mul]
  cases j with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [and_self, ↓reduceIte, add_zero, Nat.succ_ne_zero, and_false, zero_add,
      Nat.add_sub_cancel]
    have hsub : ∀ b ∈ Finset.range (k + 1),
        rSeq (k + 1 - (b + 1)) * cSeq b = rSeq (k - b) * cSeq b := by
      intro b _
      have : k + 1 - (b + 1) = k - b := by omega
      rw [this]
    rw [Finset.sum_congr rfl hsub, rSeq_conv_cSeq]
    by_cases hk : k = 0
    · subst hk; rfl
    · have hk1 : k + 1 ≠ 1 := by omega
      simp [hk, hk1]

private lemma Ssum_one_left (j : ℕ) : Ssum 1 j = if j = 0 ∨ j = 1 then 1 else 0 := by
  unfold Ssum
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  cases j with
  | zero =>
    simp [rSeq_zero, rSeq_one, cSeq]
  | succ k =>
    have h0 : ∑ b ∈ Finset.range (k + 1 + 1),
        (if 0 = 0 ∧ b = 0 then (0 : ZMod 2) else rSeq (1 - 0) * rSeq (k + 1 - b) * cSeq (0 + b - 1)) =
        if k = 0 then 1 else 0 := by
      rw [Finset.sum_range_succ']
      simp only [and_self, ↓reduceIte, add_zero, Nat.succ_ne_zero, and_false, Nat.sub_zero,
        rSeq_one, one_mul, zero_add, Nat.add_sub_cancel]
      have hsub : ∀ b ∈ Finset.range (k + 1),
          rSeq (k + 1 - (b + 1)) * cSeq b = rSeq (k - b) * cSeq b := by
        intro b _
        have : k + 1 - (b + 1) = k - b := by omega
        rw [this]
      rw [Finset.sum_congr rfl hsub, rSeq_conv_cSeq]
    have h1 : ∑ b ∈ Finset.range (k + 1 + 1),
        (if 1 = 0 ∧ b = 0 then (0 : ZMod 2) else rSeq (1 - 1) * rSeq (k + 1 - b) * cSeq (1 + b - 1)) =
        if k + 1 = 0 then 1 else 0 := by
      simp only [one_ne_zero, false_and, ↓reduceIte, Nat.sub_self, rSeq_zero, one_mul,
        Nat.add_sub_cancel_left]
      exact rSeq_conv_cSeq (k + 1)
    rw [h0, h1]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, false_or]
    by_cases hk : k = 0
    · subst hk; rfl
    · have hk1 : k + 1 ≠ 1 := by omega
      simp [hk, hk1]

private lemma Ssum_reindexed (i j : ℕ) :
    Ssum i j = ∑ u ∈ Finset.range (i + 1), ∑ v ∈ Finset.range (j + 1),
      if u = i ∧ v = j then 0 else rSeq u * rSeq v * cSeq (i + j - 1 - u - v) := by
  unfold Ssum
  rw [← Finset.sum_range_reflect _ (i + 1)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← Finset.sum_range_reflect _ (j + 1)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hui : u ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hvj : v ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have h1 : i + 1 - 1 - u = i - u := by omega
  have h2 : j + 1 - 1 - v = j - v := by omega
  have h3 : i - (i - u) = u := by omega
  have h4 : j - (j - v) = v := by omega
  rw [h1, h2, h3, h4]
  have hiff : (i - u = 0 ∧ j - v = 0) ↔ (u = i ∧ v = j) := by omega
  by_cases h : u = i ∧ v = j
  · simp [hiff, h]
  · have hn : ¬(i - u = 0 ∧ j - v = 0) := mt hiff.mp h
    simp only [hn, h, ↓reduceIte]
    have h5 : i - u + (j - v) - 1 = i + j - 1 - u - v := by omega
    rw [h5]

private lemma Ssum_step (i j : ℕ) (hi : 2 ≤ i) :
    Ssum i j + Ssum (i - 1) (j + 1) =
      (if j = 1 then rSeq i else 0) + (if i = 2 then rSeq (j + 1) else 0) := by
  rw [Ssum_reindexed i j, Ssum_reindexed (i - 1) (j + 1)]
  have hsum_ij : i - 1 + (j + 1) - 1 = i + j - 1 := by omega
  have hA : ∑ u ∈ Finset.range (i + 1), ∑ v ∈ Finset.range (j + 1),
      (if u = i ∧ v = j then (0 : ZMod 2) else rSeq u * rSeq v * cSeq (i + j - 1 - u - v)) =
      (∑ u ∈ Finset.range i, ∑ v ∈ Finset.range (j + 1),
        rSeq u * rSeq v * cSeq (i + j - 1 - u - v)) +
      (∑ v ∈ Finset.range (j + 1),
        if v = j then (0 : ZMod 2) else rSeq i * rSeq v * cSeq (i + j - 1 - i - v)) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_
      have hne : u ≠ i := ne_of_lt (Finset.mem_range.mp hu)
      simp [hne]
    · refine Finset.sum_congr rfl fun v _ => by simp
  have hB : ∑ u ∈ Finset.range (i - 1 + 1), ∑ v ∈ Finset.range (j + 1 + 1),
      (if u = i - 1 ∧ v = j + 1 then (0 : ZMod 2)
        else rSeq u * rSeq v * cSeq (i - 1 + (j + 1) - 1 - u - v)) =
      (∑ u ∈ Finset.range i, ∑ v ∈ Finset.range (j + 1),
        rSeq u * rSeq v * cSeq (i + j - 1 - u - v)) +
      (∑ u ∈ Finset.range i,
        if u = i - 1 then (0 : ZMod 2) else rSeq u * rSeq (j + 1) * cSeq (i + j - 1 - u - (j + 1))) := by
    have hrange : i - 1 + 1 = i := by omega
    rw [hrange]
    have hinner : ∀ u ∈ Finset.range i,
        ∑ v ∈ Finset.range (j + 1 + 1),
          (if u = i - 1 ∧ v = j + 1 then (0 : ZMod 2)
            else rSeq u * rSeq v * cSeq (i - 1 + (j + 1) - 1 - u - v)) =
        (∑ v ∈ Finset.range (j + 1), rSeq u * rSeq v * cSeq (i + j - 1 - u - v)) +
        (if u = i - 1 then 0 else rSeq u * rSeq (j + 1) * cSeq (i + j - 1 - u - (j + 1))) := by
      intro u _
      rw [Finset.sum_range_succ, hsum_ij]
      congr 1
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ j + 1 := ne_of_lt (Finset.mem_range.mp hv)
        simp [hne]
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  rw [hA, hB]
  have hcancel : ∀ a b c : ZMod 2, (a + b) + (a + c) = b + c := fun a b c => by
    calc (a + b) + (a + c) = (a + a) + (b + c) := by ring
      _ = 0 + (b + c) := by rw [zmod2_add_self]
      _ = b + c := zero_add _
  rw [hcancel]
  congr 1
  · rw [Finset.sum_range_succ]
    simp only [↓reduceIte, add_zero]
    cases j with
    | zero => simp
    | succ k =>
      have h1 : ∀ v ∈ Finset.range (k + 1),
          (if v = k + 1 then (0 : ZMod 2) else rSeq i * rSeq v * cSeq (i + (k + 1) - 1 - i - v)) =
          rSeq i * (rSeq v * cSeq (k - v)) := by
        intro v hv
        have hne : v ≠ k + 1 := ne_of_lt (Finset.mem_range.mp hv)
        simp only [hne, ↓reduceIte, mul_assoc]
        have hsub : i + (k + 1) - 1 - i - v = k - v := by omega
        rw [hsub]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, rSeq_conv_cSeq_symm]
      by_cases hk : k = 0
      · subst hk; simp
      · have hk1 : k + 1 ≠ 1 := by omega
        simp [hk, hk1]
  · have hrg : Finset.range i = Finset.range ((i - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ]
    simp only [↓reduceIte, add_zero]
    have h1 : ∀ u ∈ Finset.range (i - 1),
        (if u = i - 1 then (0 : ZMod 2) else
          rSeq u * rSeq (j + 1) * cSeq (i + j - 1 - u - (j + 1))) =
        rSeq (j + 1) * (rSeq u * cSeq (i - 2 - u)) := by
      intro u hu
      have hne : u ≠ i - 1 := ne_of_lt (Finset.mem_range.mp hu)
      simp only [hne, ↓reduceIte]
      have hsub : i + j - 1 - u - (j + 1) = i - 2 - u := by omega
      rw [hsub]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hr : i - 1 = (i - 2) + 1 := by omega
    rw [hr, rSeq_conv_cSeq_symm]
    by_cases hi0 : i - 2 = 0
    · have hi2 : i = 2 := by omega
      simp [hi0, hi2]
    · have hi2 : i ≠ 2 := by omega
      simp [hi0, hi2]

private lemma Ssum_eq_Qval (i : ℕ) : ∀ j : ℕ, Ssum i j = Qval i j := by
  induction i with
  | zero =>
    intro j
    rw [Ssum_zero_left]
    unfold Qval
    by_cases hj : j = 1
    · subst hj; simp
    · simp [hj]
  | succ n ih =>
    cases n with
    | zero =>
      intro j
      rw [Ssum_one_left]
      unfold Qval
      by_cases hj : j = 0 ∨ j = 1
      · rcases hj with rfl | rfl <;> simp
      · push_neg at hj
        simp [hj.1, hj.2]
    | succ k =>
      intro j
      have hstep := Ssum_step (k + 2) j (by omega)
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [hsub, ih (j + 1)] at hstep
      have hS : Ssum (k + 2) j = Qval (k + 1) (j + 1) +
          (if j = 1 then rSeq (k + 2) else 0) + (if k + 2 = 2 then rSeq (j + 1) else 0) := by
        have h0 := congrArg (· + Qval (k + 1) (j + 1)) hstep
        have hL : Ssum (k + 2) j + Qval (k + 1) (j + 1) + Qval (k + 1) (j + 1) = Ssum (k + 2) j := by
          rw [add_assoc, zmod2_add_self, add_zero]
        rw [hL] at h0
        rw [h0]
        ring
      rw [hS]
      cases j with
      | zero =>
        cases k with
        | zero => simp [Qval, rSeq_one, zmod2_add_self]
        | succ u => simp [Qval]
      | succ j' =>
        cases j' with
        | zero =>
          cases k with
          | zero => simp [Qval, rSeq_two]
          | succ u =>
            simp only [Qval]
            have h1 : ¬(u + 3 = 2) := by omega
            have h2 : 2 ≤ u + 2 := by omega
            have h4 : u + 2 + 2 - 1 = u + 3 := by omega
            simp [h1, h2, h4, zmod2_add_self]
        | succ j'' =>
          cases k with
          | zero =>
            simp only [Qval]
            have h1 : ¬(j'' + 2 = 1) := by omega
            have h3 : 2 ≤ j'' + 2 := by omega
            have h4 : 2 + (j'' + 2) - 1 = j'' + 2 + 1 := by omega
            simp [h1, h3, h4]
          | succ u =>
            simp only [Qval]
            have h3 : 2 ≤ u + 2 := by omega
            have h4 : 2 ≤ j'' + 3 := by omega
            have h5 : 2 ≤ u + 3 := by omega
            have h6 : 2 ≤ j'' + 2 := by omega
            have h7 : u + 2 + (j'' + 3) - 1 = u + 3 + (j'' + 2) - 1 := by omega
            simp [h3, h4, h5, h6, h7]

private def LR (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => if j.val ≤ i.val then rSeq (i.val - j.val) else 0

private lemma det_LR (m : ℕ) : (LR m).det = 1 := by
  have hlt : (LR m).IsLowerTriangular := by
    intro i j hij
    simp only [LR, Matrix.of_apply]
    have hnot : ¬(j.val ≤ i.val) := by
      have : i.val < j.val := Fin.lt_def.mp hij
      omega
    simp [hnot]
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  apply Finset.prod_eq_one
  intro i _
  simp [LR, rSeq_zero]

private lemma sum_fin_ite_le {m : ℕ} (k : Fin m) (f : ℕ → ZMod 2) :
    ∑ a : Fin m, (if a.val ≤ k.val then f a.val else 0) =
      ∑ a ∈ Finset.range (k.val + 1), f a := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if a ≤ k.val then f a else 0) m]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range m).filter (fun a => a ≤ k.val) = Finset.range (k.val + 1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]

private lemma LR_mul_Amat_mul_LR_transpose (m : ℕ) (i j : Fin m) :
    (LR m * Amat m * (LR m).transpose) i j = rSeq i.val * rSeq j.val + Qval i.val j.val := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, LR, Amat, Matrix.of_apply]
  have h1 : ∑ k : Fin m, (∑ a : Fin m, (if a.val ≤ i.val then rSeq (i.val - a.val) else 0) *
      eSeq (a.val + k.val)) * (if k.val ≤ j.val then rSeq (j.val - k.val) else 0) =
      ∑ a ∈ Finset.range (i.val + 1), ∑ b ∈ Finset.range (j.val + 1),
        rSeq (i.val - a) * rSeq (j.val - b) * eSeq (a + b) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin m,
        ∑ k : Fin m, (if a.val ≤ i.val then rSeq (i.val - a.val) else 0) * eSeq (a.val + k.val) *
          (if k.val ≤ j.val then rSeq (j.val - k.val) else 0) =
        if a.val ≤ i.val then
          ∑ b ∈ Finset.range (j.val + 1), rSeq (i.val - a.val) * rSeq (j.val - b) * eSeq (a.val + b)
        else 0 := by
      intro a
      by_cases hai : a.val ≤ i.val
      · simp only [hai, ↓reduceIte]
        have hrew : ∀ k : Fin m,
            rSeq (i.val - a.val) * eSeq (a.val + k.val) *
              (if k.val ≤ j.val then rSeq (j.val - k.val) else 0) =
            if k.val ≤ j.val then rSeq (i.val - a.val) * rSeq (j.val - k.val) * eSeq (a.val + k.val)
            else 0 := by
          intro k
          split_ifs <;> ring
        simp_rw [hrew]
        exact sum_fin_ite_le j (fun b => rSeq (i.val - a.val) * rSeq (j.val - b) * eSeq (a.val + b))
      · simp only [hai, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner]
    exact sum_fin_ite_le i (fun a => ∑ b ∈ Finset.range (j.val + 1),
      rSeq (i.val - a) * rSeq (j.val - b) * eSeq (a + b))
  rw [h1, ← Ssum_eq_Qval]
  unfold Ssum
  have hsplit : ∀ a ∈ Finset.range (i.val + 1), ∀ b ∈ Finset.range (j.val + 1),
      rSeq (i.val - a) * rSeq (j.val - b) * eSeq (a + b) =
      (if a = 0 ∧ b = 0 then rSeq i.val * rSeq j.val else 0) +
      (if a = 0 ∧ b = 0 then 0 else rSeq (i.val - a) * rSeq (j.val - b) * cSeq (a + b - 1)) := by
    intro a _ b _
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      simp [eSeq]
    · simp only [hab, ↓reduceIte, zero_add]
      have hpos : 1 ≤ a + b := by omega
      rw [eSeq_eq_cSeq (a + b) hpos]
  have hsum : ∑ a ∈ Finset.range (i.val + 1), ∑ b ∈ Finset.range (j.val + 1),
      rSeq (i.val - a) * rSeq (j.val - b) * eSeq (a + b) =
      (∑ a ∈ Finset.range (i.val + 1), ∑ b ∈ Finset.range (j.val + 1),
        if a = 0 ∧ b = 0 then rSeq i.val * rSeq j.val else 0) +
      (∑ a ∈ Finset.range (i.val + 1), ∑ b ∈ Finset.range (j.val + 1),
        if a = 0 ∧ b = 0 then 0 else rSeq (i.val - a) * rSeq (j.val - b) * cSeq (a + b - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b hb => hsplit a ha b hb
  rw [hsum]
  congr 1
  rw [Finset.sum_range_succ']
  have hrest : ∑ a ∈ Finset.range i.val, ∑ b ∈ Finset.range (j.val + 1),
      (if a + 1 = 0 ∧ b = 0 then rSeq i.val * rSeq j.val else 0) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    simp
  rw [hrest, zero_add, Finset.sum_range_succ']
  have hrest2 : ∑ b ∈ Finset.range j.val,
      (if 0 = 0 ∧ b + 1 = 0 then rSeq i.val * rSeq j.val else 0) = 0 := by
    apply Finset.sum_eq_zero; intro b _; simp
  rw [hrest2, zero_add]
  simp

private lemma det_Amat (m : ℕ) :
    (Amat m).det = if m % 4 = 0 ∨ m % 4 = 1 then 1 else 0 := by
  match m with
  | 0 => simp [Amat]
  | 1 => simp [Amat, eSeq]
  | n + 2 =>
    let M1 := LR (n + 2) * Amat (n + 2) * (LR (n + 2)).transpose
    have hdet1 : (Amat (n + 2)).det = M1.det := by
      simp only [M1, Matrix.det_mul, Matrix.det_transpose, det_LR, one_mul, mul_one]
    let E1 : Matrix (Fin (n + 2)) (Fin (n + 2)) (ZMod 2) :=
      Matrix.of fun i j => if i = j ∨ (i.val = 0 ∧ j.val = 1) then 1 else 0
    have hdetE1 : E1.det = 1 := by
      have hut : E1.IsUpperTriangular := by
        intro i j hij
        simp only [E1, Matrix.of_apply]
        have hlt : j.val < i.val := Fin.lt_def.mp hij
        have h1 : i ≠ j := fun h => by subst h; omega
        have h2 : ¬(i.val = 0 ∧ j.val = 1) := by omega
        simp only [h1, h2, or_self, ↓reduceIte]
      rw [Matrix.det_of_isUpperTriangular hut]
      apply Finset.prod_eq_one
      intro i _; simp [E1]
    let M2 := E1 * M1 * E1.transpose
    have hdet2 : M1.det = M2.det := by
      simp only [M2, Matrix.det_mul, Matrix.det_transpose, hdetE1, one_mul, mul_one]
    have hE1_mul : ∀ (X : Matrix (Fin (n + 2)) (Fin (n + 2)) (ZMod 2)) (i j : Fin (n + 2)),
        (E1 * X) i j = if i.val = 0 then X 0 j + X ⟨1, by omega⟩ j else X i j := by
      intro X i j
      simp only [Matrix.mul_apply, E1, Matrix.of_apply]
      by_cases hi : i.val = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0
        simp only [Fin.val_zero, ↓reduceIte]
        have h01 : (0 : Fin (n + 2)) ≠ ⟨1, by omega⟩ := by intro h; cases h
        rw [Finset.sum_eq_add (0 : Fin (n + 2)) ⟨1, by omega⟩ h01
          (fun k _ h => by
            have hne0 : (0 : Fin (n + 2)) ≠ k := h.1.symm
            have hne1 : k.val ≠ 1 := fun heq => h.2 (Fin.ext heq)
            simp [hne0, hne1])
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [hki.symm, hi]
        · intro h; exact absurd (Finset.mem_univ i) h
    have hM2_00 : M2 0 0 = 1 := by
      have hM2 : M2 0 0 = (E1 * M1) 0 0 + (E1 * M1) 0 ⟨1, by omega⟩ := by
        simp only [M2, Matrix.mul_apply, Matrix.transpose_apply, E1, Matrix.of_apply]
        have h01 : (0 : Fin (n + 2)) ≠ ⟨1, by omega⟩ := by intro h; cases h
        rw [Finset.sum_eq_add (0 : Fin (n + 2)) ⟨1, by omega⟩ h01
          (fun k _ h => by
            have hne0 : (0 : Fin (n + 2)) ≠ k := h.1.symm
            have hne1 : k.val ≠ 1 := fun heq => h.2 (Fin.ext heq)
            simp [hne0, hne1])
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      rw [hM2, hE1_mul, hE1_mul]
      simp only [Fin.val_zero, ↓reduceIte, M1, LR_mul_Amat_mul_LR_transpose, Qval,
        rSeq_zero, rSeq_one]
      norm_num
      decide
    have hM2_0j : ∀ j : Fin (n + 1), M2 0 j.succ = 0 := by
      intro j
      have hM2 : M2 0 j.succ = (E1 * M1) 0 j.succ := by
        simp only [M2, Matrix.mul_apply, Matrix.transpose_apply, E1, Matrix.of_apply]
        rw [Finset.sum_eq_single j.succ]
        · simp
        · intro k _ hkj
          have hne0 : j.succ.val ≠ 0 := by simp
          simp [hkj.symm, hne0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hM2, hE1_mul]
      simp only [Fin.val_zero, ↓reduceIte, M1, LR_mul_Amat_mul_LR_transpose, rSeq_zero, rSeq_one,
        one_mul]
      cases j with
      | mk jv hjv =>
        cases jv with
        | zero =>
          simp only [Fin.val_succ, Qval]
          decide
        | succ jv' =>
          have hQ0 : Qval 0 (jv' + 2) = 0 := by unfold Qval; simp
          have hQ1 : Qval 1 (jv' + 2) = 0 := by unfold Qval; simp
          simp only [Fin.val_succ, hQ0, hQ1, add_zero, zmod2_add_self]
    have hM2_sub : M2.submatrix Fin.succ Fin.succ = M1.submatrix Fin.succ Fin.succ := by
      ext i j
      simp only [Matrix.submatrix_apply, M2]
      have h1 : (E1 * M1 * E1.transpose) i.succ j.succ = (E1 * M1) i.succ j.succ := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, E1, Matrix.of_apply]
        rw [Finset.sum_eq_single j.succ]
        · simp
        · intro k _ hkj
          have hne0 : j.succ.val ≠ 0 := by simp
          simp [hkj.symm, hne0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, hE1_mul]
      have hne0 : i.succ.val ≠ 0 := by simp
      simp [hne0]
    have hdetM2 : M2.det = (M1.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_row_zero M2, Fin.sum_univ_succ]
      have htail : ∀ j : Fin (n + 1),
          (-1 : ZMod 2) ^ (j.succ : ℕ) * M2 0 j.succ *
            (M2.submatrix Fin.succ j.succ.succAbove).det = 0 := by
        intro j; rw [hM2_0j j]; ring
      simp only [Fin.val_zero, pow_zero, one_mul, hM2_00, Finset.sum_eq_zero fun j _ => htail j,
        add_zero]
      have h0 : M2.submatrix Fin.succ (Fin.succAbove 0) = M2.submatrix Fin.succ Fin.succ := by
        ext i j; simp [Fin.succAbove_zero]
      rw [h0, hM2_sub]
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := M1.submatrix Fin.succ Fin.succ
    let E2 : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
      Matrix.of fun i j => if i = j then 1 else if j = 0 then rSeq (i.val + 1) else 0
    have hdetE2 : E2.det = 1 := by
      have hlt : E2.IsLowerTriangular := by
        intro i j hij
        simp only [E2, Matrix.of_apply]
        have h1 : i ≠ j := ne_of_lt hij
        have h2 : j ≠ 0 := by
          intro h0; subst h0; exact not_lt_of_ge (Fin.zero_le i) hij
        simp [h1, h2]
      rw [Matrix.det_of_isLowerTriangular _ hlt]
      apply Finset.prod_eq_one
      intro i _; simp [E2]
    let Wt := E2 * W
    have hdetW : W.det = Wt.det := by
      simp only [Wt, Matrix.det_mul, hdetE2, one_mul]
    have hW_entry : ∀ a b : Fin (n + 1),
        W a b = if a = 0 ∧ b = 0 then 0
          else if a = 0 then rSeq (b.val + 1)
          else if b = 0 then rSeq (a.val + 1)
          else rSeq (a.val + 1) * rSeq (b.val + 1) + rSeq (a.val + b.val + 1) := by
      intro a b
      simp only [W, M1, Matrix.submatrix_apply, LR_mul_Amat_mul_LR_transpose, Fin.val_succ]
      by_cases ha : a = 0
      · subst ha
        by_cases hb : b = 0
        · subst hb; simp [Qval, rSeq_one]; decide
        · have hQ : Qval 1 (b.val + 1) = 0 := by
            unfold Qval
            simp [hb]
          simp only [Fin.val_zero, zero_add, rSeq_one, one_mul, hQ, add_zero, hb, and_false,
            ↓reduceIte]
      · by_cases hb : b = 0
        · subst hb
          have hQ : Qval (a.val + 1) 1 = 0 := by
            unfold Qval
            simp [ha]
          simp only [Fin.val_zero, zero_add, rSeq_one, mul_one, hQ, add_zero, ha, false_and,
            ↓reduceIte]
        · have hav : 1 ≤ a.val := Nat.pos_of_ne_zero (fun h => ha (Fin.ext h))
          have hbv : 1 ≤ b.val := Nat.pos_of_ne_zero (fun h => hb (Fin.ext h))
          have hQ : Qval (a.val + 1) (b.val + 1) = rSeq (a.val + b.val + 1) := by
            unfold Qval
            have h1 : 2 ≤ a.val + 1 := by omega
            have h2 : 2 ≤ b.val + 1 := by omega
            have h3 : a.val + 1 + (b.val + 1) - 1 = a.val + b.val + 1 := by omega
            simp [ha, hb, h1, h2, h3]
          simp only [hQ, ha, hb, and_self, ↓reduceIte]
    have hE2_mul : ∀ (i j : Fin (n + 1)),
        Wt i j = if i = 0 then W 0 j else W i j + rSeq (i.val + 1) * W 0 j := by
      intro i j
      simp only [Wt, Matrix.mul_apply, E2, Matrix.of_apply]
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk0; simp [hk0, hk0.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_add i 0 hi
          (fun k _ h => by simp [h.1.symm, h.2])
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
        simp [hi]
    have hWt_00 : Wt 0 0 = MH (n + 1) 0 0 + 1 := by
      rw [hE2_mul, hW_entry]
      simp [MH, rSeq_one, zmod2_add_self]
    have hWt_rest : ∀ i j : Fin (n + 1), ¬(i = 0 ∧ j = 0) → Wt i j = MH (n + 1) i j := by
      intro i j hne
      rw [hE2_mul]
      by_cases hi : i = 0
      · subst hi
        have hj : j ≠ 0 := fun h => hne ⟨rfl, h⟩
        simp [hj, hW_entry, MH]
      · by_cases hj : j = 0
        · subst hj
          simp [hi, hW_entry, MH]
        · simp only [hi, hj, ↓reduceIte, hW_entry, and_self, MH, Matrix.of_apply]
          have h0 : rSeq (i.val + 1) * rSeq (j.val + 1) + rSeq (i.val + 1) * rSeq (j.val + 1) = 0 :=
            zmod2_add_self _
          calc rSeq (i.val + 1) * rSeq (j.val + 1) + rSeq (i.val + j.val + 1) +
              rSeq (i.val + 1) * rSeq (j.val + 1)
              = (rSeq (i.val + 1) * rSeq (j.val + 1) + rSeq (i.val + 1) * rSeq (j.val + 1)) +
                rSeq (i.val + j.val + 1) := by ring
            _ = rSeq (i.val + j.val + 1) := by rw [h0, zero_add]
    have hdetWt : Wt.det = (MH (n + 1)).det + ((MH (n + 1)).submatrix Fin.succ Fin.succ).det :=
      det_flip_00 Wt (MH (n + 1)) hWt_00 hWt_rest
    have hMHsub : (MH (n + 1)).submatrix Fin.succ Fin.succ = MH3 n := by
      ext i j
      simp only [Matrix.submatrix_apply, MH, MH3, Matrix.of_apply, Fin.val_succ]
      have : i.val + 1 + (j.val + 1) + 1 = i.val + j.val + 3 := by omega
      rw [this]
    rw [hdet1, hdet2, hdetM2]
    change W.det = _
    rw [hdetW, hdetWt, hMHsub, det_MH, det_MH3]
    have hmod : (n / 2) % 2 = 0 ↔ ¬((n + 2) % 4 = 0 ∨ (n + 2) % 4 = 1) := by omega
    by_cases h : (n / 2) % 2 = 0
    · simp [h, hmod.mp h, zmod2_add_self]
    · have h' : (n + 2) % 4 = 0 ∨ (n + 2) % 4 = 1 := by omega
      simp [h, h']

/-! Part 5: Final theorem -/

private lemma det_Smat (n : ℕ) :
    (Smat (n + 1)).det = if n % 8 = 1 ∨ n % 8 = 6 then 0 else 1 := by
  cases n with
  | zero =>
    simp [Smat, sSeq]
  | succ m =>
    obtain ⟨p, hp'⟩ : ∃ p, (m + 2 + 1) / 2 = p + 1 := ⟨(m + 2 + 1) / 2 - 1, by omega⟩
    obtain ⟨q, hq'⟩ : ∃ q, (m + 2) / 2 = q + 1 := ⟨(m + 2) / 2 - 1, by omega⟩
    let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ Fin (m + 2) :=
      (Equiv.sumCongr (finCongr hp'.symm) (finCongr hq'.symm)).trans (evenOddEquiv (m + 2))
    have heq : (Smat (m + 2)).submatrix e e =
        Matrix.fromBlocks (Amat (p + 1)) (E00 : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2))
          (E00 : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2)).transpose (Bmat (q + 1)) := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inl, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Smat, Amat, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
          have h : 2 * i.val + 2 * j.val = 2 * (i.val + j.val) := by omega
          rw [h, sSeq_two_mul]
        | inr j =>
          simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Smat, E00, Matrix.of_apply, Matrix.fromBlocks_apply₁₂]
          have h : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
          rw [h, sSeq_two_mul_add_one]
          have hiff : i.val + j.val = 0 ↔ i = 0 ∧ j = 0 := by
            constructor
            · intro h0
              have hi0 : i.val = 0 := by omega
              have hj0 : j.val = 0 := by omega
              exact ⟨Fin.ext hi0, Fin.ext hj0⟩
            · rintro ⟨rfl, rfl⟩; rfl
          simp [hiff]
      | inr i =>
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Smat, E00, Matrix.transpose_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₁]
          have h : (2 * i.val + 1) + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
          rw [h, sSeq_two_mul_add_one]
          have hiff : i.val + j.val = 0 ↔ j = 0 ∧ i = 0 := by
            constructor
            · intro h0
              have hi0 : i.val = 0 := by omega
              have hj0 : j.val = 0 := by omega
              exact ⟨Fin.ext hj0, Fin.ext hi0⟩
            · rintro ⟨rfl, rfl⟩; rfl
          rw [if_congr hiff rfl rfl]
        | inr j =>
          simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply,
            Sum.map_inr, finCongr_apply, evenOddEquiv, Equiv.coe_fn_mk, Fin.val_cast,
            Smat, Bmat, Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
          have h : (2 * i.val + 1) + (2 * j.val + 1) = 2 * (i.val + j.val + 1) := by omega
          rw [h, sSeq_two_mul]
    rw [← Matrix.det_submatrix_equiv_self e, heq, det_fromBlocks_E00]
    have hAsub : (Amat (p + 1)).submatrix Fin.succ Fin.succ = Mh p := by
      ext i j
      simp only [Matrix.submatrix_apply, Amat, Mh, Matrix.of_apply, Fin.val_succ]
      have h : i.val + 1 + (j.val + 1) = (i.val + j.val) + 2 := by omega
      rw [h]; rfl
    have hBsub : (Bmat (q + 1)).submatrix Fin.succ Fin.succ = MH q := by
      ext i j
      simp only [Matrix.submatrix_apply, Bmat, MH, Matrix.of_apply, Fin.val_succ]
      have h : i.val + 1 + (j.val + 1) + 1 = (i.val + j.val + 1) + 2 := by omega
      rw [h]; rfl
    rw [hAsub, hBsub, det_Mh, det_MH, mul_one, det_Amat, det_Bmat]
    have hiff : ((p + 1) % 4 = 0 ∨ (p + 1) % 4 = 1) ∧ (q + 1) % 2 = 1 ↔
        (m + 1) % 8 = 1 ∨ (m + 1) % 8 = 6 := by omega
    have hqne : q + 1 ≠ 0 := by omega
    by_cases hA : (p + 1) % 4 = 0 ∨ (p + 1) % 4 = 1
    · by_cases hB : (q + 1) % 2 = 1
      · have h8 : (m + 1) % 8 = 1 ∨ (m + 1) % 8 = 6 := hiff.mp ⟨hA, hB⟩
        simp [hA, hB, hqne, h8, zmod2_add_self]
      · have h8 : ¬((m + 1) % 8 = 1 ∨ (m + 1) % 8 = 6) := fun h => hB (hiff.mpr h).2
        simp [hA, hB, hqne, h8]
    · have h8 : ¬((m + 1) % 8 = 1 ∨ (m + 1) % 8 = 6) := fun h => hA (hiff.mpr h).1
      simp [hA, h8]

private lemma int_mod_two_eq_of_zmod2 (z : ℤ) (b : Bool)
    (h : (z : ZMod 2) = if b then 0 else 1) :
    z % 2 = if b then 0 else 1 := by
  have hz : (z : ZMod 2) = ((z % 2 : ℤ) : ZMod 2) := by
    have hdiv := Int.emod_add_mul_ediv z 2
    have hcast := congrArg (Int.castRingHom (ZMod 2)) hdiv
    simp only [map_add, map_mul, eq_intCast, Int.cast_ofNat] at hcast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, add_zero] at hcast
    exact hcast.symm
  rw [hz] at h
  rcases Int.emod_two_eq_zero_or_one z with h0 | h1
  · rw [h0] at h ⊢
    cases b
    · simp at h
    · rfl
  · rw [h1] at h ⊢
    cases b
    · rfl
    · simp at h

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n
  let rueppel : PowerSeries ℤ :=
    PowerSeries.mk fun m => if ∃ k : ℕ, m = 2 ^ k - 1 then 1 else 0
  let rueppelDec : PowerSeries ℤ :=
    PowerSeries.mk fun m => if m + 1 = 2 ^ Nat.log2 (m + 1) then 1 else 0
  have hreq : rueppel = rueppelDec := by
    ext m
    simp only [rueppel, rueppelDec, PowerSeries.coeff_mk, exists_pow_two_sub_one_iff]
  let reciprocalAtSquare : PowerSeries ℤ :=
    PowerSeries.subst (PowerSeries.X ^ 2) (PowerSeries.invOfUnit rueppel 1)
  let series : PowerSeries ℤ := 1 - PowerSeries.X + PowerSeries.X ^ 2 * reciprocalAtSquare
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j => PowerSeries.coeff (i.val + j.val) series
  change M.det % 2 = if n % 8 = 1 ∨ n % 8 = 6 then 0 else 1
  have hcast : (M.det : ZMod 2) = (Smat (n + 1)).det := by
    have hmap := RingHom.map_det (Int.castRingHom (ZMod 2)) M
    change (M.det : ZMod 2) = ((Int.castRingHom (ZMod 2)).mapMatrix M).det at hmap
    rw [hmap]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, M, Smat,
      Matrix.of_apply, series, reciprocalAtSquare, hreq]
    exact coeff_series_mod2 (i.val + j.val)
  rw [det_Smat] at hcast
  have hbool := int_mod_two_eq_of_zmod2 M.det (decide (n % 8 = 1 ∨ n % 8 = 6))
  by_cases h8 : n % 8 = 1 ∨ n % 8 = 6
  · simp only [h8, decide_true, ↓reduceIte] at hbool hcast ⊢
    exact hbool hcast
  · simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte] at hbool hcast ⊢
    exact hbool hcast
