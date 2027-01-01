import Target
import Mathlib

open PowerSeries
open scoped BigOperators

theorem geom_coeff (sign : ℤ) (step t : ℕ) :
    PowerSeries.coeff t (tripodGeometric sign step) =
      if step ∣ t then sign ^ (t / step) else 0 := by
  simp [tripodGeometric]

theorem geom_mul (sign : ℤ) (step : ℕ) (hstep : 0 < step) :
    tripodGeometric sign step * (1 - PowerSeries.C sign * PowerSeries.X ^ step) = 1 := by
  ext t
  rw [mul_sub, mul_one, map_sub]
  by_cases ht : t < step
  · have hzero : PowerSeries.coeff t
        (tripodGeometric sign step * (PowerSeries.C sign * PowerSeries.X ^ step)) = 0 := by
      rw [← mul_assoc, PowerSeries.coeff_mul_X_pow']
      simp [not_le.mpr ht]
    rw [hzero, sub_zero, geom_coeff]
    by_cases ht0 : t = 0
    · subst ht0
      simp [PowerSeries.coeff_one]
    · have hnd : ¬ step ∣ t := by
        intro hd
        have : step ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hd
        omega
      simp [hnd, PowerSeries.coeff_one, ht0]
  · have hle : step ≤ t := le_of_not_gt ht
    have hshift : PowerSeries.coeff t
        (tripodGeometric sign step * (PowerSeries.C sign * PowerSeries.X ^ step)) =
        sign * PowerSeries.coeff (t - step) (tripodGeometric sign step) := by
      rw [← mul_assoc, PowerSeries.coeff_mul_X_pow', ite_eq_left hle, PowerSeries.coeff_mul_C]
      ring
    rw [hshift, geom_coeff, geom_coeff]
    have hdiv : step ∣ t ↔ step ∣ (t - step) := by
      constructor
      · intro hd
        exact Nat.dvd_sub hd (dvd_refl step)
      · intro hd
        have := Nat.dvd_add hd (dvd_refl step)
        rwa [Nat.sub_add_cancel hle] at this
    by_cases hd : step ∣ t
    · have hd' : step ∣ (t - step) := hdiv.mp hd
      simp [hd, hd']
      have hpos : 0 < t / step := Nat.div_pos hle hstep
      have hsub : (t - step) / step = t / step - 1 := by
        have htmul : step * (t / step) = t := Nat.mul_div_cancel' hd
        have : t - step = step * (t / step - 1) := by
          have h1 : step * (t / step - 1) + step = step * (t / step) := by
            have hs : (t / step - 1).succ = t / step := Nat.succ_pred_eq_of_pos hpos
            calc
              step * (t / step - 1) + step = step * ((t / step - 1) + 1) := by ring
              _ = step * (t / step - 1).succ := by rw [Nat.succ_eq_add_one]
              _ = step * (t / step) := by rw [hs]
          omega
        rw [this, Nat.mul_div_cancel_left _ hstep]
      rw [hsub]
      have : sign ^ (t / step) = sign * sign ^ (t / step - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]
        rw [pow_succ, mul_comm]
      rw [this]
      simp [PowerSeries.coeff_one]
      omega
    · have hd' : ¬ step ∣ (t - step) := mt hdiv.mpr hd
      simp [hd, hd', PowerSeries.coeff_one]
      omega

theorem geom_one (step : ℕ) (hstep : 0 < step) :
    tripodGeometric 1 step * (1 - (PowerSeries.X : PowerSeries ℤ) ^ step) = 1 := by
  simpa using geom_mul 1 step hstep

noncomputable def evenGeom (n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, tripodGeometric 1 (2 * (j + 1))

noncomputable def evenDen (n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (j + 1)))

noncomputable def oddPoch (m n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1 + 2 * j))

noncomputable def oddGeom (start len : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range len, tripodGeometric 1 (start + 2 * j)

theorem evenGeom_mul_evenDen (n : ℕ) : evenGeom n * evenDen n = 1 := by
  unfold evenGeom evenDen
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  exact geom_one (2 * (j + 1)) (by omega)

theorem oddGeom_succ (start len : ℕ) :
    oddGeom start (len + 1) = oddGeom start len * tripodGeometric 1 (start + 2 * len) := by
  unfold oddGeom
  rw [Finset.prod_range_succ]

theorem oddPoch_succ (m n : ℕ) :
    oddPoch m (n + 1) = oddPoch m n * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1 + 2 * n)) := by
  unfold oddPoch
  rw [Finset.prod_range_succ]

theorem oddGeom_mul_oddPoch (m n : ℕ) :
    oddGeom (2 * m + 1) n * oddPoch m n = 1 := by
  unfold oddGeom oddPoch
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  exact geom_one (2 * m + 1 + 2 * j) (by omega)

noncomputable def qterm (m n : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ (2 * n) * evenGeom n * oddPoch m n

noncomputable def qsum (m M : ℕ) : PowerSeries ℤ :=
  ∑ n ∈ Finset.range (M + 1), qterm m n

noncomputable def qrhs (m M : ℕ) : PowerSeries ℤ :=
  (∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) * evenGeom M

theorem evenGeom_succ (k : ℕ) :
    evenGeom (k + 1) = evenGeom k * tripodGeometric 1 (2 * (k + 1)) := by
  unfold evenGeom
  rw [Finset.prod_range_succ]

theorem qbinom_even (m M : ℕ) : qsum m M = qrhs m M := by
  induction M with
  | zero =>
    simp [qsum, qrhs, qterm, evenGeom, oddPoch]
  | succ M ih =>
    have hP : evenGeom (M + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (M + 1))) = evenGeom M := by
      calc
        evenGeom (M + 1) * (1 - X ^ (2 * (M + 1)))
            = evenGeom M * (tripodGeometric 1 (2 * (M + 1)) * (1 - X ^ (2 * (M + 1)))) := by
              rw [evenGeom_succ]; ring
        _ = evenGeom M := by rw [geom_one (2 * (M + 1)) (by omega), mul_one]
    have hU : qterm m (M + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (M + 1))) =
        X ^ (2 * (M + 1)) * evenGeom M * oddPoch m (M + 1) := by
      unfold qterm
      calc
        X ^ (2 * (M + 1)) * evenGeom (M + 1) * oddPoch m (M + 1) * (1 - X ^ (2 * (M + 1)))
            = X ^ (2 * (M + 1)) * (evenGeom (M + 1) * (1 - X ^ (2 * (M + 1)))) * oddPoch m (M + 1) := by ring
        _ = X ^ (2 * (M + 1)) * evenGeom M * oddPoch m (M + 1) := by rw [hP]
    have hB : oddPoch m (M + 1) =
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1)) *
          ∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j)) := by
      unfold oddPoch
      rw [Finset.prod_range_succ']
      have : (∏ i ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1 + 2 * (i + 1)))) =
          ∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 2
        omega
      rw [this]
      simp
      ring
    have hRsucc : qrhs m (M + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (M + 1))) =
        (∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * M)) * evenGeom M := by
      unfold qrhs
      rw [Finset.prod_range_succ]
      calc
        (∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) *
            (1 - X ^ (2 * m + 3 + 2 * M)) * evenGeom (M + 1) * (1 - X ^ (2 * (M + 1)))
          = (∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) *
            (1 - X ^ (2 * m + 3 + 2 * M)) * (evenGeom (M + 1) * (1 - X ^ (2 * (M + 1)))) := by ring
        _ = _ := by rw [hP]
    have hPS : qsum m (M + 1) = qsum m M + qterm m (M + 1) := by
      unfold qsum
      rw [Finset.sum_range_succ]
    have key : qsum m (M + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (M + 1))) =
        qrhs m (M + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (M + 1))) := by
      rw [hPS, add_mul, ih, hU, hRsucc, hB]
      unfold qrhs
      ring
    have hunit : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (M + 1))) *
        tripodGeometric 1 (2 * (M + 1)) = 1 := by
      rw [mul_comm]
      exact geom_one (2 * (M + 1)) (by omega)
    calc
      qsum m (M + 1)
          = qsum m (M + 1) * ((1 - X ^ (2 * (M + 1))) * tripodGeometric 1 (2 * (M + 1))) := by
            rw [hunit, mul_one]
      _ = (qsum m (M + 1) * (1 - X ^ (2 * (M + 1)))) * tripodGeometric 1 (2 * (M + 1)) := by ring
      _ = (qrhs m (M + 1) * (1 - X ^ (2 * (M + 1)))) * tripodGeometric 1 (2 * (M + 1)) := by rw [key]
      _ = qrhs m (M + 1) * ((1 - X ^ (2 * (M + 1))) * tripodGeometric 1 (2 * (M + 1))) := by ring
      _ = qrhs m (M + 1) := by rw [hunit, mul_one]

noncomputable def towerPos (start len : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range len, tripodGeometric 1 (start + 2 * j)

theorem towerPos_eq_oddGeom (start len : ℕ) : towerPos start len = oddGeom start len := rfl

theorem towerPos_split (m n L : ℕ) :
    towerPos (2 * m + 1) (n + L) = oddGeom (2 * m + 1) n * towerPos (2 * m + 2 * n + 1) L := by
  unfold towerPos oddGeom
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  omega

theorem tower_factor (m n L : ℕ) :
    oddPoch m n * towerPos (2 * m + 1) (n + L) = towerPos (2 * m + 2 * n + 1) L := by
  rw [towerPos_split]
  have h := oddGeom_mul_oddPoch m n
  calc
    oddPoch m n * (oddGeom (2 * m + 1) n * towerPos (2 * m + 2 * n + 1) L)
        = (oddGeom (2 * m + 1) n * oddPoch m n) * towerPos (2 * m + 2 * n + 1) L := by ring
    _ = towerPos (2 * m + 2 * n + 1) L := by rw [h, one_mul]

def Agree (D : ℕ) (f g : PowerSeries ℤ) : Prop := ∀ t ≤ D, coeff t f = coeff t g

theorem geom_high (sign : ℤ) (step D : ℕ) (h : D < step) : Agree D (tripodGeometric sign step) 1 := by
  intro t ht
  rw [geom_coeff]
  by_cases ht0 : t = 0
  · subst ht0
    simp [coeff_one]
  · have hnd : ¬ step ∣ t := by
      intro hd
      have : step ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hd
      omega
    simp [hnd, coeff_one, ht0]

theorem Agree.mul_left {D : ℕ} {f g : PowerSeries ℤ} (h : Agree D f g) (k : PowerSeries ℤ) :
    Agree D (k * f) (k * g) := by
  intro t ht
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hxsum : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.2 (by omega)]

theorem Agree.prod_high (sign : ℤ) (step : ℕ → ℕ) (s : Finset ℕ) (D : ℕ)
    (hs : ∀ i ∈ s, D < step i) :
    Agree D (∏ i ∈ s, tripodGeometric sign (step i)) 1 := by
  induction s using Finset.induction_on with
  | empty =>
    intro t ht
    simp
  | insert a s ha ih =>
    intro t ht
    rw [Finset.prod_insert ha]
    have ha' : D < step a := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, D < step i := fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have h1 := geom_high sign (step a) D ha'
    have h2 := ih hs'
    have hmul : coeff t (tripodGeometric sign (step a) * ∏ i ∈ s, tripodGeometric sign (step i)) =
        coeff t ((1 : PowerSeries ℤ) * 1) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hxsum : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [h1 x.1 (by omega), h2 x.2 (by omega)]
    simpa using hmul

theorem towerPos_agree_extend (start L L' D : ℕ) (hL : ∀ j, L ≤ j → D < start + 2 * j) (hLL : L ≤ L') :
    Agree D (towerPos start L') (towerPos start L) := by
  have hsplit : towerPos start L' = towerPos start L * ∏ j ∈ Finset.Ico L L', tripodGeometric 1 (start + 2 * j) := by
    unfold towerPos
    rw [← Finset.prod_union]
    · congr 1
      ext j
      simp [Finset.mem_range, Finset.mem_Ico]
      omega
    · refine Finset.disjoint_left.2 ?_
      intro j hj1 hj2
      simp [Finset.mem_range] at hj1
      simp [Finset.mem_Ico] at hj2
      omega
  rw [hsplit]
  have htail : Agree D (∏ j ∈ Finset.Ico L L', tripodGeometric 1 (start + 2 * j)) 1 := by
    apply Agree.prod_high
    intro j hj
    simp [Finset.mem_Ico] at hj
    exact hL j hj.1
  intro t ht
  have := Agree.mul_left htail (towerPos start L) t ht
  simpa using this

theorem tower_eq_poch_mul (m n L : ℕ) :
    towerPos (2 * m + 2 * n + 1) L =
      oddPoch m n * towerPos (2 * m + 1) (n + L) :=
  (tower_factor m n L).symm


theorem inner_agree (m d : ℕ) :
    Agree d
      (∑ n ∈ Finset.range (d + 1),
        (X : PowerSeries ℤ) ^ (2 * n) * evenGeom n * towerPos (2 * m + 2 * n + 1) (d + 1))
      (qrhs m d * towerPos (2 * m + 1) (2 * d + 3)) := by
  intro t ht
  have hterm : ∀ n ∈ Finset.range (d + 1),
      coeff t ((X : PowerSeries ℤ) ^ (2 * n) * evenGeom n * towerPos (2 * m + 2 * n + 1) (d + 1)) =
        coeff t (qterm m n * towerPos (2 * m + 1) (2 * d + 3)) := by
    intro n hn
    have hn' : n ≤ d := by
      simp [Finset.mem_range] at hn
      omega
    have hrew :
        (X : PowerSeries ℤ) ^ (2 * n) * evenGeom n * towerPos (2 * m + 2 * n + 1) (d + 1) =
          qterm m n * towerPos (2 * m + 1) (n + (d + 1)) := by
      rw [tower_eq_poch_mul]
      unfold qterm
      ring
    rw [hrew]
    have hagree : Agree d (towerPos (2 * m + 1) (2 * d + 3))
        (towerPos (2 * m + 1) (n + (d + 1))) := by
      apply towerPos_agree_extend
      · intro j hj
        omega
      · omega
    exact (Agree.mul_left hagree (qterm m n) t ht).symm
  rw [map_sum, Finset.sum_congr rfl hterm, ← map_sum, ← Finset.sum_mul]
  have hq : ∑ n ∈ Finset.range (d + 1), qterm m n = qrhs m d := by
    change qsum m d = qrhs m d
    exact qbinom_even m d
  rw [hq]

theorem towerPos_succ_front (start len : ℕ) :
    towerPos start (len + 1) = tripodGeometric 1 start * towerPos (start + 2) len := by
  unfold towerPos
  rw [Finset.prod_range_succ']
  have : (∏ j ∈ Finset.range len, tripodGeometric 1 (start + 2 * (j + 1))) =
      ∏ j ∈ Finset.range len, tripodGeometric 1 (start + 2 + 2 * j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    omega
  rw [this]
  simp
  ring

theorem cancel_qrhs_tower (m d : ℕ) :
    Agree d
      (qrhs m d * towerPos (2 * m + 1) (2 * d + 3))
      (tripodGeometric 1 (2 * m + 1) * evenGeom d *
        towerPos (2 * m + 3 + 2 * d) (d + 2)) := by
  -- split tower into first factor, next d factors, and tail
  have hsplit : towerPos (2 * m + 1) (2 * d + 3) =
      tripodGeometric 1 (2 * m + 1) *
        towerPos (2 * m + 3) d *
        towerPos (2 * m + 3 + 2 * d) (d + 2) := by
    rw [towerPos_succ_front]
    have h2 : towerPos (2 * m + 3) (d + (d + 2)) =
        towerPos (2 * m + 3) d * towerPos (2 * m + 3 + 2 * d) (d + 2) := by
      unfold towerPos
      rw [Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      omega
    have hlen : 2 * d + 2 = d + (d + 2) := by omega
    have hstart : 2 * m + 1 + 2 = 2 * m + 3 := by omega
    rw [hstart, hlen, h2]
    ring
  rw [hsplit]
  unfold qrhs
  -- cancel prod (1 - X^(2m+3+2j)) with towerPos (2m+3) d
  have hcancel : (∏ j ∈ Finset.range d, (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) *
      towerPos (2 * m + 3) d = 1 := by
    unfold towerPos
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [mul_comm]
    exact geom_one (2 * m + 3 + 2 * j) (by omega)
  intro t ht
  congr 1
  calc
    (∏ j ∈ Finset.range d, (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) * evenGeom d *
        (tripodGeometric 1 (2 * m + 1) * towerPos (2 * m + 3) d *
          towerPos (2 * m + 3 + 2 * d) (d + 2))
      = tripodGeometric 1 (2 * m + 1) * evenGeom d *
          (((∏ j ∈ Finset.range d, (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) *
            towerPos (2 * m + 3) d) *
            towerPos (2 * m + 3 + 2 * d) (d + 2)) := by ring
    _ = tripodGeometric 1 (2 * m + 1) * evenGeom d *
          towerPos (2 * m + 3 + 2 * d) (d + 2) := by rw [hcancel, one_mul]
    _ = tripodGeometric 1 (2 * m + 1) * evenGeom d *
          towerPos (2 * m + 3 + 2 * d) (d + 2) := by
          rfl

def CoeffNonneg (f : PowerSeries ℤ) : Prop := ∀ t, 0 ≤ coeff t f

theorem nonneg_one : CoeffNonneg (1 : PowerSeries ℤ) := by
  intro t
  simp [coeff_one]
  split_ifs <;> omega

theorem nonneg_geom_one (step : ℕ) : CoeffNonneg (tripodGeometric 1 step) := by
  intro t
  rw [geom_coeff]
  split_ifs <;> simp

theorem nonneg_mul {f g : PowerSeries ℤ} (hf : CoeffNonneg f) (hg : CoeffNonneg g) : CoeffNonneg (f * g) := by
  intro t
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_nonneg
  intro x hx
  exact mul_nonneg (hf x.1) (hg x.2)

theorem nonneg_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → PowerSeries ℤ)
    (hf : ∀ i ∈ s, CoeffNonneg (f i)) : CoeffNonneg (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using nonneg_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact nonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem nonneg_X_pow (k : ℕ) : CoeffNonneg ((X : PowerSeries ℤ) ^ k) := by
  intro t
  rw [coeff_X_pow]
  split_ifs <;> omega

theorem nonneg_evenGeom (n : ℕ) : CoeffNonneg (evenGeom n) := by
  unfold evenGeom
  exact nonneg_prod _ _ fun j _ => nonneg_geom_one _

theorem nonneg_towerPos (start len : ℕ) : CoeffNonneg (towerPos start len) := by
  unfold towerPos
  exact nonneg_prod _ _ fun j _ => nonneg_geom_one _

theorem geom_pair (k : ℕ) (hk : 0 < k) :
    tripodGeometric 1 k * tripodGeometric (-1) k = tripodGeometric 1 (2 * k) := by
  have h1 := geom_mul 1 k hk
  have h2 := geom_mul (-1) k hk
  have h3 := geom_mul 1 (2 * k) (by omega)
  have hfac : (1 - PowerSeries.C (1 : ℤ) * X ^ k) * (1 - PowerSeries.C (-1 : ℤ) * X ^ k) =
      1 - PowerSeries.C (1 : ℤ) * X ^ (2 * k) := by
    simp [pow_mul]
    ring
  have hprod :
      (tripodGeometric 1 k * tripodGeometric (-1) k) *
        ((1 - PowerSeries.C (1 : ℤ) * X ^ k) * (1 - PowerSeries.C (-1 : ℤ) * X ^ k)) = 1 := by
    calc
      (tripodGeometric 1 k * tripodGeometric (-1) k) *
          ((1 - PowerSeries.C (1 : ℤ) * X ^ k) * (1 - PowerSeries.C (-1 : ℤ) * X ^ k))
        = (tripodGeometric 1 k * (1 - PowerSeries.C (1 : ℤ) * X ^ k)) *
          (tripodGeometric (-1) k * (1 - PowerSeries.C (-1 : ℤ) * X ^ k)) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  have htarget : tripodGeometric 1 (2 * k) *
      ((1 - PowerSeries.C (1 : ℤ) * X ^ k) * (1 - PowerSeries.C (-1 : ℤ) * X ^ k)) = 1 := by
    rw [hfac]
    exact h3
  have hinv : ((1 - PowerSeries.C (1 : ℤ) * X ^ k) * (1 - PowerSeries.C (-1 : ℤ) * X ^ k)) *
      tripodGeometric 1 (2 * k) = 1 := by
    rw [mul_comm]
    exact htarget
  calc
    tripodGeometric 1 k * tripodGeometric (-1) k
        = (tripodGeometric 1 k * tripodGeometric (-1) k) * 1 := by rw [mul_one]
    _ = (tripodGeometric 1 k * tripodGeometric (-1) k) *
        (((1 - PowerSeries.C (1 : ℤ) * X ^ k) * (1 - PowerSeries.C (-1 : ℤ) * X ^ k)) *
          tripodGeometric 1 (2 * k)) := by rw [hinv]
    _ = ((tripodGeometric 1 k * tripodGeometric (-1) k) *
        ((1 - PowerSeries.C (1 : ℤ) * X ^ k) * (1 - PowerSeries.C (-1 : ℤ) * X ^ k))) *
          tripodGeometric 1 (2 * k) := by ring
    _ = tripodGeometric 1 (2 * k) := by rw [hprod, one_mul]

noncomputable def leftNeg (m : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range m, tripodGeometric (-1) (2 * (j + 1))

noncomputable def evenGeom4 (m : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range m, tripodGeometric 1 (4 * (j + 1))

theorem evenGeom_split (m k : ℕ) :
    evenGeom (m + k) = evenGeom m * ∏ j ∈ Finset.range k, tripodGeometric 1 (2 * (m + j + 1)) := by
  unfold evenGeom
  rw [Finset.prod_range_add]

theorem leftNeg_mul_evenGeom (m : ℕ) : leftNeg m * evenGeom m = evenGeom4 m := by
  unfold leftNeg evenGeom evenGeom4
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have := geom_pair (2 * (j + 1)) (by omega)
  rw [mul_comm]
  convert this using 2
  ring

theorem coeff_trunc_expand (d : ℕ) :
    tripodCoeff 2 1 2 (-1) 1 1 d =
      ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
        coeff d
          ((X : PowerSeries ℤ) ^ (m + 2 * n) * leftNeg m * evenGeom n *
            towerPos (2 * (m + n) + 1) (d + 1)) := by
  unfold tripodCoeff tripodTrunc
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  simp [leftNeg, evenGeom, towerPos, mul_assoc, mul_left_comm, mul_comm]
  ring_nf
  simp [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]

theorem Agree.mul_right {D : ℕ} {f g : PowerSeries ℤ} (h : Agree D f g) (k : PowerSeries ℤ) :
    Agree D (f * k) (g * k) := by
  intro t ht
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hxsum : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.1 (by omega)]

theorem Agree.trans {D : ℕ} {f g h : PowerSeries ℤ} (h1 : Agree D f g) (h2 : Agree D g h) :
    Agree D f h := fun t ht => (h1 t ht).trans (h2 t ht)

theorem inner_sum_agree (m d : ℕ) :
    Agree d
      (∑ n ∈ Finset.range (d + 1),
        (X : PowerSeries ℤ) ^ (m + 2 * n) * leftNeg m * evenGeom n *
          towerPos (2 * (m + n) + 1) (d + 1))
      ((X : PowerSeries ℤ) ^ m * leftNeg m *
        (tripodGeometric 1 (2 * m + 1) * evenGeom d *
          towerPos (2 * m + 3 + 2 * d) (d + 2))) := by
  have hfactor :
      ∑ n ∈ Finset.range (d + 1),
        (X : PowerSeries ℤ) ^ (m + 2 * n) * leftNeg m * evenGeom n *
          towerPos (2 * (m + n) + 1) (d + 1) =
      ((X : PowerSeries ℤ) ^ m * leftNeg m) *
        ∑ n ∈ Finset.range (d + 1),
          (X : PowerSeries ℤ) ^ (2 * n) * evenGeom n *
            towerPos (2 * m + 2 * n + 1) (d + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have : 2 * (m + n) + 1 = 2 * m + 2 * n + 1 := by omega
    rw [this, pow_add]
    ring
  rw [hfactor]
  have h1 := Agree.mul_left (inner_agree m d) ((X : PowerSeries ℤ) ^ m * leftNeg m)
  have h2 := Agree.mul_left (cancel_qrhs_tower m d)
    ((X : PowerSeries ℤ) ^ m * leftNeg m)
  exact Agree.trans h1 h2

theorem left_combine (m d : ℕ) (hm : m ≤ d) :
    leftNeg m * evenGeom d =
      evenGeom4 m * ∏ j ∈ Finset.range (d - m), tripodGeometric 1 (2 * (m + j + 1)) := by
  have hd : d = m + (d - m) := by omega
  rw [hd, evenGeom_split, ← mul_assoc, leftNeg_mul_evenGeom]
  simp

theorem nonneg_even_tail (m d : ℕ) :
    CoeffNonneg (∏ j ∈ Finset.range (d - m), tripodGeometric 1 (2 * (m + j + 1))) := by
  exact nonneg_prod _ _ fun j _ => nonneg_geom_one _

theorem nonneg_evenGeom4 (m : ℕ) : CoeffNonneg (evenGeom4 m) := by
  unfold evenGeom4
  exact nonneg_prod _ _ fun j _ => nonneg_geom_one _

theorem coeff_X_pow_mul_zero (k d : ℕ) (g : PowerSeries ℤ) (h : d < k) :
    coeff d ((X : PowerSeries ℤ) ^ k * g) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

theorem nonneg_summand (m d : ℕ) :
    0 ≤ coeff d
      ((X : PowerSeries ℤ) ^ m * leftNeg m *
        (tripodGeometric 1 (2 * m + 1) * evenGeom d *
          towerPos (2 * m + 3 + 2 * d) (d + 2))) := by
  by_cases hm : m ≤ d
  · have hre :
        (X : PowerSeries ℤ) ^ m * leftNeg m *
          (tripodGeometric 1 (2 * m + 1) * evenGeom d *
            towerPos (2 * m + 3 + 2 * d) (d + 2)) =
        (X : PowerSeries ℤ) ^ m *
          (leftNeg m * evenGeom d) *
          tripodGeometric 1 (2 * m + 1) *
          towerPos (2 * m + 3 + 2 * d) (d + 2) := by ring
    rw [hre, left_combine m d hm]
    apply nonneg_mul
    · apply nonneg_mul
      · apply nonneg_mul
        · exact nonneg_X_pow m
        · exact nonneg_mul (nonneg_evenGeom4 m) (nonneg_even_tail m d)
      · exact nonneg_geom_one _
    · exact nonneg_towerPos _ _
  · have : d < m := by omega
    have hre :
        (X : PowerSeries ℤ) ^ m * leftNeg m *
          (tripodGeometric 1 (2 * m + 1) * evenGeom d *
            towerPos (2 * m + 3 + 2 * d) (d + 2)) =
        (X : PowerSeries ℤ) ^ m *
          (leftNeg m * (tripodGeometric 1 (2 * m + 1) * evenGeom d *
            towerPos (2 * m + 3 + 2 * d) (d + 2))) := by ring
    rw [hre, coeff_X_pow_mul_zero m d _ this]

theorem mixed_negative_nonneg (d : ℕ) : 0 ≤ tripodCoeff 2 1 2 (-1) 1 1 d := by
  rw [coeff_trunc_expand]
  apply Finset.sum_nonneg
  intro m hm
  rw [← map_sum]
  have hagree := inner_sum_agree m d d le_rfl
  rw [hagree]
  exact nonneg_summand m d
