-- trureturing-ref: e8102a42be70a5db8b230836ace855fc185cd64b
import Target
import D5.S1.Recurrence.Algebraic.MatharA174193OrderFourRecurrence

open PowerSeries

private theorem square_root_unique {s t : PowerSeries ℚ}
    (hs : IsSqrtOneSubFourX s) (ht : IsSqrtOneSubFourX t) : s = t := by
  obtain ⟨hs0, hs2⟩ := hs
  obtain ⟨ht0, ht2⟩ := ht
  have hsum : s + t ≠ 0 := by
    intro h
    have h0 := congrArg (coeff 0) h
    simp only [map_add, map_zero] at h0
    rw [hs0, ht0] at h0
    norm_num at h0
  have hd : (s - t) * (s + t) = 0 := by
    calc
      _ = s ^ 2 - t ^ 2 := by ring
      _ = 0 := by rw [hs2, ht2, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hsum)

private noncomputable def catalanRoot : PowerSeries ℚ :=
  1 - 2 * X * catalanSeries.map (Nat.castRingHom ℚ)

private theorem catalanRoot_spec : IsSqrtOneSubFourX catalanRoot := by
  let c := catalanSeries.map (Nat.castRingHom ℚ)
  have hc : c ^ 2 * X + 1 = c := by
    simpa [c] using congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      catalanSeries_sq_mul_X_add_one
  refine ⟨?_, ?_⟩
  · simp [catalanRoot, coeff_zero_eq_constantCoeff_apply]
  · change (1 - 2 * X * c) ^ 2 = 1 - 4 * X
    linear_combination 4 * X * hc

private theorem catalanRoot_coeff_succ (n : ℕ) :
    coeff (n + 1) catalanRoot = -2 * (catalan n : ℚ) := by
  have hexp : catalanRoot =
      1 - PowerSeries.C (2 : ℚ) * (X * catalanSeries.map (Nat.castRingHom ℚ)) := by
    simp [catalanRoot, map_ofNat, mul_assoc]
  rw [hexp, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero n), coeff_C_mul,
    coeff_succ_X_mul, coeff_map, catalanSeries_coeff]
  push_cast
  ring

private theorem series_initial {s A : PowerSeries ℚ}
    (hs : IsSqrtOneSubFourX s) (hA : IsSeriesA s A) :
    coeff 0 A = 1 ∧ coeff 1 A = 1 ∧ coeff 2 A = 2 ∧ coeff 3 A = 6 := by
  obtain rfl := square_root_unique hs catalanRoot_spec
  have S0 := catalanRoot_spec.1
  have S1 : coeff 1 catalanRoot = -2 := by
    rw [catalanRoot_coeff_succ 0]
    norm_num
  have S2 : coeff 2 catalanRoot = -2 := by
    rw [catalanRoot_coeff_succ 1]
    norm_num
  have S3 : coeff 3 catalanRoot = -4 := by
    rw [catalanRoot_coeff_succ 2]
    have h : catalan 2 = 2 := by norm_num [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
    norm_num [h]
  have S4 : coeff 4 catalanRoot = -10 := by
    rw [catalanRoot_coeff_succ 3]
    have h : catalan 3 = 5 := by norm_num [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
    norm_num [h]
  have S5 : coeff 5 catalanRoot = -28 := by
    rw [catalanRoot_coeff_succ 4]
    have h : catalan 4 = 14 := by norm_num [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
    norm_num [h]
  have hp : matharP =
      1 - C (8 : ℚ) * X + C (13 : ℚ) * X ^ 2 + C (24 : ℚ) * X ^ 3 -
        C (48 : ℚ) * X ^ 4 := by simp [matharP, map_ofNat]
  have hb : matharB * catalanRoot =
      catalanRoot - C (6 : ℚ) * (X * catalanRoot) + (X ^ 2 * catalanRoot) +
        C (34 : ℚ) * (X ^ 3 * catalanRoot) - C (26 : ℚ) * (X ^ 4 * catalanRoot) -
          C (4 : ℚ) * (X ^ 5 * catalanRoot) := by
    simp only [matharB, map_ofNat]
    ring
  have hd : 2 * X ^ 2 * (1 - X) * (1 - 4 * X) ^ 2 * A =
      C (2 : ℚ) * (X ^ 2 * A) - C (18 : ℚ) * (X ^ 3 * A) +
        C (48 : ℚ) * (X ^ 4 * A) - C (32 : ℚ) * (X ^ 5 * A) := by
    simp only [map_ofNat]
    ring
  change 2 * X ^ 2 * (1 - X) * (1 - 4 * X) ^ 2 * A = matharP - matharB * catalanRoot at hA
  rw [hd, hp, hb] at hA
  have h2 := congrArg (coeff 2) hA
  have h3 := congrArg (coeff 3) hA
  have h4 := congrArg (coeff 4) hA
  have h5 := congrArg (coeff 5) hA
  norm_num only [map_add, map_sub, coeff_C_mul, coeff_X, coeff_X_pow, coeff_one,
    coeff_succ_X_mul, coeff_X_pow_mul', S0, S1, S2, S3, S4, S5,
    Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceSub, ite_true, ite_false, zero_add,
    add_zero, mul_zero, mul_one, one_mul, sub_zero] at h2 h3 h4 h5
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def recurrenceValue (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  let m : ℚ := n;
  -(m + 2) * (404489 * m - 1866368) * a n
    + (3147815 * m ^ 2 - 8680082 * m - 14098754) * a (n - 1)
    + 2 * (-2336439 * m ^ 2 + 652022 * m + 14514849) * a (n - 2)
    + 8 * (-1044770 * m ^ 2 + 10585023 * m - 20370553) * a (n - 3)
    + 8 * (642982 * m - 2004177) * (2 * m - 9) * a (n - 4)

private theorem centralBinom_step (n : ℕ) :
    (Nat.centralBinom (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) / ((n : ℚ) + 1) := by
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm ((Nat.centralBinom (n + 1) : ℚ))]
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

private theorem closed_recurrence (n : ℕ) (hn : 4 ≤ n) : recurrenceValue aClosed n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hk : (2 : ℚ) * (k : ℚ) - 1 ≠ 0 := by
    cases k with
    | zero => norm_num
    | succ k =>
      push_cast
      have h : (0 : ℚ) ≤ k := by positivity
      exact ne_of_gt (by linarith)
  have h1 : (k + 4) - 1 = k + 3 := by omega
  have h2 : (k + 4) - 2 = k + 2 := by omega
  have h3 : (k + 4) - 3 = k + 1 := by omega
  have h4 : (k + 4) - 4 = k := by omega
  simp only [recurrenceValue, h1, h2, h3, h4, aClosed, matharF]
  rw [centralBinom_step (k + 3), centralBinom_step (k + 2),
    centralBinom_step (k + 1), centralBinom_step k]
  push_cast
  have hk_nonneg : (0 : ℚ) ≤ (k : ℚ) := by positivity
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp (disch := first | assumption | positivity | (apply ne_of_gt; linarith))
  ring_nf
  have hk' : (-1 : ℚ) + (k : ℚ) * 2 ≠ 0 := by
    intro heq
    exact hk (by linarith)
  field_simp (disch := first | assumption | positivity | (apply ne_of_gt; linarith))
  ring

private theorem recurrence_leading_ne_zero (n : ℕ) (hn : 4 ≤ n) :
    -((n : ℚ) + 2) * (404489 * (n : ℚ) - 1866368) ≠ 0 := by
  apply mul_ne_zero
  · exact neg_ne_zero.mpr (by positivity)
  · rcases eq_or_lt_of_le hn with h | h
    · subst n
      norm_num
    · have h5 : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast h
      exact ne_of_gt (by linarith)

private theorem closed_coefficients {s A : PowerSeries ℚ}
    (hs : IsSqrtOneSubFourX s) (hA : IsSeriesA s A)
    (recurrence : ∀ n, 4 ≤ n → recurrenceValue (fun k => coeff k A) n = 0) :
    ∀ n, coeff n A = aClosed n := by
  obtain ⟨ha0, ha1, ha2, ha3⟩ := series_initial hs hA
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · have h1 := ih (n - 1) (by omega)
      have h2 := ih (n - 2) (by omega)
      have h3 := ih (n - 3) (by omega)
      have h4 := ih (n - 4) (by omega)
      have hArec := recurrence n hn
      have hClosed := closed_recurrence n hn
      simp only [recurrenceValue, h1, h2, h3, h4] at hArec
      unfold recurrenceValue at hClosed
      have hzero :
          (-((n : ℚ) + 2) * (404489 * (n : ℚ) - 1866368)) *
            (coeff n A - aClosed n) = 0 := by
        linear_combination hArec - hClosed
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (recurrence_leading_ne_zero n hn))
    · have hn' : n ≤ 3 := by omega
      interval_cases n <;>
        norm_num [aClosed, matharF, Nat.centralBinom, Nat.choose, ha0, ha1, ha2, ha3]

open D5.S1.Recurrence.Algebraic.MatharA174193OrderFourRecurrence in
private theorem upstream_series {s A : PowerSeries ℚ}
    (hs : IsSqrtOneSubFourX s) (hA : IsSeriesA s A) : IsSourceSeries A :=
  ⟨s, by simpa only [coeff_zero_eq_constantCoeff_apply] using hs.1, hs.2, hA⟩

open D5.S1.Recurrence.Algebraic.MatharA174193OrderFourRecurrence in
theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A, s, hs0, hs2, hA⟩ := result.1
    exact ⟨s, A, ⟨by simpa only [coeff_zero_eq_constantCoeff_apply] using hs0, hs2⟩, hA⟩
  · intro s A t A' hs hA ht hA'
    obtain rfl := square_root_unique hs ht
    change D * A = P - B * s at hA
    change D * A' = P - B * s at hA'
    have hD : D ≠ 0 := by
      unfold D p
      have hradicand : (1 - 4 * X : PowerSeries ℚ) ≠ 0 := by
        intro h
        have h0 := congrArg constantCoeff h
        norm_num [map_ofNat] at h0
      have hunit : (1 - X : PowerSeries ℚ) ≠ 0 := by
        intro h
        have h0 := congrArg constantCoeff h
        norm_num at h0
      have htwo : (2 : PowerSeries ℚ) ≠ 0 := by
        intro h
        have h0 := congrArg constantCoeff h
        norm_num [map_ofNat] at h0
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero htwo (pow_ne_zero _ X_ne_zero)) hunit)
        (pow_ne_zero _ hradicand)
    exact mul_left_cancel₀ hD (hA.trans hA'.symm)
  · intro s A hs hA
    have hrec := result.2 A (upstream_series hs hA)
    exact ⟨closed_coefficients hs hA hrec, fun n hn => (hrec n hn).symm⟩
