import Teorema685DescomposicionKGeUno

namespace CuadradosMagicos3x3.Nivel3.Seccion8_24.Verificado685

open CuadradosMagicos3x3.Nivel3.Seccion8_24

/-!
# Verificación estructural y motores del Teorema #685 de MILO

Este módulo extiende el extracto puro `Teorema685DescomposicionKGeUno.lean` con cuatro motores
estructurales certificados en Lean 4.36.0 + Mathlib:

1. **Motor 1 (`motor_1_unicidad_y_cota_multiplicativa`):** Unicidad del cociente `k ≥ 1`,
   no nulidad `s ≠ 0`, `1 ≤ s^2`, `k ≤ N_star`, equivalencia exacta `k = 1 ↔ N_star = s^2`,
   y descenso estricto `4 * k ≤ N_star` (con `k < N_star`) siempre que `2 ≤ |s|`.
2. **Motor 2 (`motor_2_descenso_norma_gaussiana_y_forma_H`):** Puente diofántico completo de la
   Sección 8.24: si `F2 * N_star = KA^2 + L_tilde_A^2`, `0 < N_star`, `s ∣ KA`, `s ∣ L_tilde_A`
   y `IsCoprime (s^2) F2`, entonces el cociente `k ≥ 1` del Teorema `#685` satisface el descenso
   exacto `F2 * k = K1^2 + L1^2` y `F2 * N_star + 8 * KA^2 = s^2 * (F2 * k + 8 * K1^2)`.
3. **Motor 3 (`motor_3_invarianza_signo_y_no_trivialidad`):** Invarianza frente al signo `(-s)^2 = s^2`,
   imposibilidad de `s = 0`, y piso `2 * s^2 ≤ N_star` (con `8 ≤ N_star`) cuando `1 < k` y `2 ≤ |s|`.
4. **Motor 4 (`motor_4_necesidad_hipotesis_y_testigos_exactos`):** Necesidad estricta de `0 < N_star`
   (contraejemplos `N_star = -9` y `N_star = 0`), necesidad de coprimalidad `(F2, s, N_star) = (25, 5, 17)`,
   y testigo concreto de descenso `(F2, s, N_star, KA, L_tilde_A) = (25, 13, 2873, 247, 104)`
   con `k = 17`, `K1 = 19`, `L1 = 8` y `H = 559897 = 13^2 * 3313`.
-/

/-- **Motor 1 (Unicidad del cociente, caracterización de igualdad y descenso estricto):**
    Bajo `0 < N_star` y `s^2 ∣ N_star`, el cociente `k ≥ 1` es único, `s ≠ 0`, `1 ≤ s^2`,
    `k ≤ N_star`, `k = 1 ↔ N_star = s^2`, y si `2 ≤ |s|` entonces `4 ≤ s^2`, `4 * k ≤ N_star`
    y `k < N_star`. -/
theorem motor_1_unicidad_y_cota_multiplicativa
    (s N_star : ℤ) (hN_pos : 0 < N_star) (hs2_N : s ^ 2 ∣ N_star) :
    ∃ k : ℤ,
      1 ≤ k ∧
      N_star = k * s ^ 2 ∧
      s ≠ 0 ∧
      1 ≤ s ^ 2 ∧
      k ≤ N_star ∧
      (k = 1 ↔ N_star = s ^ 2) ∧
      (∀ k' : ℤ, N_star = k' * s ^ 2 → k' = k) ∧
      (2 ≤ |s| → 4 ≤ s ^ 2 ∧ 4 * k ≤ N_star ∧ k < N_star) := by
  obtain ⟨k, hk_ge, hk_eq, _⟩ := descomposicion_k_ge_uno_de_s_cuadrado s N_star hN_pos hs2_N
  have hs_ne : s ≠ 0 := by
    intro hs0
    subst hs0
    simp at hk_eq
    omega
  have hs2_pos : 0 < s ^ 2 := by
    have hnn : 0 ≤ s ^ 2 := sq_nonneg s
    have hne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
    omega
  have hs2_ge1 : 1 ≤ s ^ 2 := by omega
  have hk_le : k ≤ N_star := by
    have h1 : k * 1 ≤ k * s ^ 2 := mul_le_mul_of_nonneg_left hs2_ge1 (by omega)
    omega
  have hiff : k = 1 ↔ N_star = s ^ 2 := by
    constructor
    · intro h1; rw [hk_eq, h1, one_mul]
    · intro hEq
      have hmul : k * s ^ 2 = 1 * s ^ 2 := by rw [← hk_eq, one_mul, hEq]
      exact mul_right_cancel₀ (by omega : s ^ 2 ≠ 0) hmul
  have huniq : ∀ k' : ℤ, N_star = k' * s ^ 2 → k' = k := by
    intro k' hk'
    have hmul : k' * s ^ 2 = k * s ^ 2 := by rw [← hk', hk_eq]
    exact mul_right_cancel₀ (by omega : s ^ 2 ≠ 0) hmul
  have hdesc : 2 ≤ |s| → 4 ≤ s ^ 2 ∧ 4 * k ≤ N_star ∧ k < N_star := by
    intro habs
    have h4 : 4 ≤ s ^ 2 := by
      rcases le_or_gt 0 s with hs | hs
      · rw [abs_of_nonneg hs] at habs
        have hmul : (2 : ℤ) * 2 ≤ s * s := mul_le_mul habs habs (by omega) hs
        have hsq : s * s = s ^ 2 := by ring
        rw [hsq] at hmul; omega
      · rw [abs_of_neg hs] at habs
        have hmul : (2 : ℤ) * 2 ≤ (-s) * (-s) := mul_le_mul habs habs (by omega) (by omega)
        have hsq : (-s) * (-s) = s ^ 2 := by ring
        rw [hsq] at hmul; omega
    have h4k : 4 * k ≤ N_star := by
      have hmul : k * 4 ≤ k * s ^ 2 := mul_le_mul_of_nonneg_left h4 (by omega)
      rw [← hk_eq] at hmul
      omega
    exact ⟨h4, h4k, by omega⟩
  exact ⟨k, hk_ge, hk_eq, hs_ne, hs2_ge1, hk_le, hiff, huniq, hdesc⟩

/-- **Motor 2 (Puente diofántico completo de descenso en la norma y en la forma `H`):**
    Si `F2 * N_star = KA^2 + L_tilde_A^2`, `0 < N_star`, `s ∣ KA`, `s ∣ L_tilde_A` y
    `IsCoprime (s^2) F2`, entonces existen `k ≥ 1` y coordenadas reducidas `K1, L1 : ℤ`
    tales que `N_star = k * s^2`, `KA = s * K1`, `L_tilde_A = s * L1`,
    `F2 * k = K1^2 + L1^2` y `F2 * N_star + 8 * KA^2 = s^2 * (F2 * k + 8 * K1^2)`. -/
theorem motor_2_descenso_norma_gaussiana_y_forma_H
    (s KA L_tilde_A F2 N_star : ℤ)
    (hN_pos : 0 < N_star)
    (h_norm : F2 * N_star = KA ^ 2 + L_tilde_A ^ 2)
    (hs_KA : s ∣ KA) (hs_LA : s ∣ L_tilde_A)
    (hcop : IsCoprime (s ^ 2) F2) :
    ∃ k K1 L1 : ℤ,
      1 ≤ k ∧
      N_star = k * s ^ 2 ∧
      s ^ 2 ≤ N_star ∧
      KA = s * K1 ∧
      L_tilde_A = s * L1 ∧
      F2 * k = K1 ^ 2 + L1 ^ 2 ∧
      F2 * N_star + 8 * KA ^ 2 = s ^ 2 * (F2 * k + 8 * K1 ^ 2) := by
  have hK2 : s ^ 2 ∣ KA ^ 2 := by
    simpa only [pow_two] using mul_dvd_mul hs_KA hs_KA
  have hL2 : s ^ 2 ∣ L_tilde_A ^ 2 := by
    simpa only [pow_two] using mul_dvd_mul hs_LA hs_LA
  have hdvd_prod : s ^ 2 ∣ F2 * N_star := by
    rw [h_norm]
    exact dvd_add hK2 hL2
  have hs2_N : s ^ 2 ∣ N_star := hcop.dvd_of_dvd_mul_left hdvd_prod
  obtain ⟨k, hk_ge, hk_eq, hbound⟩ := descomposicion_k_ge_uno_de_s_cuadrado s N_star hN_pos hs2_N
  obtain ⟨K1, hK1⟩ := hs_KA
  obtain ⟨L1, hL1⟩ := hs_LA
  have hs2_ne : s ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk_eq
    omega
  have hnorm_scaled : (F2 * k) * s ^ 2 = (K1 ^ 2 + L1 ^ 2) * s ^ 2 := by
    calc (F2 * k) * s ^ 2 = F2 * (k * s ^ 2) := by ring
      _ = F2 * N_star := by rw [← hk_eq]
      _ = KA ^ 2 + L_tilde_A ^ 2 := h_norm
      _ = (s * K1) ^ 2 + (s * L1) ^ 2 := by rw [hK1, hL1]
      _ = (K1 ^ 2 + L1 ^ 2) * s ^ 2 := by ring
  have hnorm_red : F2 * k = K1 ^ 2 + L1 ^ 2 := mul_right_cancel₀ hs2_ne hnorm_scaled
  have hH : F2 * N_star + 8 * KA ^ 2 = s ^ 2 * (F2 * k + 8 * K1 ^ 2) := by
    rw [hk_eq, hK1]
    ring
  exact ⟨k, K1, L1, hk_ge, hk_eq, hbound, hK1, hL1, hnorm_red, hH⟩

/-- **Motor 3 (Invarianza de signo, imposibilidad de `s = 0` y piso no trivial):**
    La descomposición es invariante al cambiar `s` por `-s`, descarta `s = 0`, y si
    `1 < k` con `2 ≤ |s|` garantiza `2 * s^2 ≤ N_star` y `8 ≤ N_star`. -/
theorem motor_3_invarianza_signo_y_no_trivialidad
    (s N_star : ℤ) (hN_pos : 0 < N_star) (hs2_N : s ^ 2 ∣ N_star) :
    ((-s) ^ 2 ∣ N_star) ∧
    (s ≠ 0) ∧
    (∀ k : ℤ, N_star = k * s ^ 2 → N_star = k * (-s) ^ 2) ∧
    (∀ k : ℤ, N_star = k * s ^ 2 → 2 ≤ k → 2 ≤ |s| → 2 * s ^ 2 ≤ N_star ∧ 8 ≤ N_star) := by
  have hsq : (-s) ^ 2 = s ^ 2 := neg_sq s
  have hdvd_neg : (-s) ^ 2 ∣ N_star := by rw [hsq]; exact hs2_N
  obtain ⟨k, _, hk_eq, _⟩ := descomposicion_k_ge_uno_de_s_cuadrado s N_star hN_pos hs2_N
  have hs_ne : s ≠ 0 := by
    intro h0; subst h0; simp at hk_eq; omega
  refine ⟨hdvd_neg, hs_ne, ?_, ?_⟩
  · intro k' hk'; rw [hsq]; exact hk'
  · intro k' hk' hk2 habs
    have h4 : 4 ≤ s ^ 2 := by
      rcases le_or_gt 0 s with hs | hs
      · rw [abs_of_nonneg hs] at habs
        have hmul : (2 : ℤ) * 2 ≤ s * s := mul_le_mul habs habs (by omega) hs
        have hsq : s * s = s ^ 2 := by ring
        rw [hsq] at hmul; omega
      · rw [abs_of_neg hs] at habs
        have hmul : (2 : ℤ) * 2 ≤ (-s) * (-s) := mul_le_mul habs habs (by omega) (by omega)
        have hsq : (-s) * (-s) = s ^ 2 := by ring
        rw [hsq] at hmul; omega
    have h2s2 : 2 * s ^ 2 ≤ N_star := by
      have hmul : 2 * s ^ 2 ≤ k' * s ^ 2 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg s)
      omega
    exact ⟨h2s2, by omega⟩

/-- **Motor 4 (Necesidad de hipótesis y testigos diofánticos exactos):**
    1. Sin `0 < N_star`, `3^2 ∣ (-9)` y `3^2 ∣ 0` no admiten `k ≥ 1`.
    2. Sin `IsCoprime (s^2) F2`, `(F2, s, N_star, KA, LA) = (25, 5, 17, 20, 5)` cumple
       `25 * 17 = 20^2 + 5^2`, `5 ∣ 20`, `5 ∣ 5`, pero `¬ (5^2 ∣ 17)`.
    3. Testigo concreto de descenso completo: `(F2, s, N_star, KA, LA) = (25, 13, 2873, 247, 104)`
       con `k = 17`, `K1 = 19`, `L1 = 8`, `IsCoprime (13^2) 25`, `25 * 17 = 19^2 + 8^2`
       y `H = 25 * 2873 + 8 * 247^2 = 559897 = 13^2 * 3313`. -/
theorem motor_4_necesidad_hipotesis_y_testigos_exactos :
    ((3 : ℤ) ^ 2 ∣ (-9 : ℤ) ∧ ¬ ∃ k : ℤ, 1 ≤ k ∧ (-9 : ℤ) = k * 3 ^ 2) ∧
    ((3 : ℤ) ^ 2 ∣ (0 : ℤ) ∧ ¬ ∃ k : ℤ, 1 ≤ k ∧ (0 : ℤ) = k * 3 ^ 2) ∧
    ((25 : ℤ) * 17 = 20 ^ 2 + 5 ^ 2 ∧ (5 : ℤ) ∣ 20 ∧ (5 : ℤ) ∣ 5 ∧ ¬ ((5 : ℤ) ^ 2 ∣ 17)) ∧
    ((25 : ℤ) * 2873 = 247 ^ 2 + 104 ^ 2 ∧
      (13 : ℤ) ∣ 247 ∧ (13 : ℤ) ∣ 104 ∧
      IsCoprime ((13 : ℤ) ^ 2) 25 ∧
      (2873 : ℤ) = 17 * 13 ^ 2 ∧
      (25 : ℤ) * 17 = 19 ^ 2 + 8 ^ 2 ∧
      (25 : ℤ) * 2873 + 8 * 247 ^ 2 = 13 ^ 2 * ((25 : ℤ) * 17 + 8 * 19 ^ 2)) := by
  refine ⟨⟨⟨-1, by omega⟩, ?_⟩, ⟨⟨0, by omega⟩, ?_⟩,
          ⟨by omega, ⟨4, by omega⟩, ⟨1, by omega⟩, ?_⟩,
          ⟨by omega, ⟨19, by omega⟩, ⟨8, by omega⟩, ?_, by omega, by omega, by omega⟩⟩
  · rintro ⟨k, hk, heq⟩; omega
  · rintro ⟨k, hk, heq⟩; omega
  · rintro ⟨k, heq⟩; omega
  · exact ⟨4, -27, by ring⟩

/-- **Teorema Maestro del Paquete #152 (Teorema #685 de MILO):**
    Integra el Teorema `#685` (`descomposicion_k_ge_uno_de_s_cuadrado`) con los cuatro motores
    estructurales de unicidad/descenso, puente diofántico en la norma y la forma `H`, invarianza
    de signo, y testigos exactos de necesidad. -/
theorem teorema_maestro_685 :
    (∀ s N_star : ℤ, 0 < N_star → s ^ 2 ∣ N_star →
      ∃ k : ℤ, 1 ≤ k ∧ N_star = k * s ^ 2 ∧ s ^ 2 ≤ N_star) ∧
    (∀ s N_star : ℤ, 0 < N_star → s ^ 2 ∣ N_star →
      ∃ k : ℤ,
        1 ≤ k ∧ N_star = k * s ^ 2 ∧ s ≠ 0 ∧ 1 ≤ s ^ 2 ∧ k ≤ N_star ∧
        (k = 1 ↔ N_star = s ^ 2) ∧
        (∀ k' : ℤ, N_star = k' * s ^ 2 → k' = k) ∧
        (2 ≤ |s| → 4 ≤ s ^ 2 ∧ 4 * k ≤ N_star ∧ k < N_star)) ∧
    (∀ s KA L_tilde_A F2 N_star : ℤ,
      0 < N_star → F2 * N_star = KA ^ 2 + L_tilde_A ^ 2 →
      s ∣ KA → s ∣ L_tilde_A → IsCoprime (s ^ 2) F2 →
      ∃ k K1 L1 : ℤ,
        1 ≤ k ∧ N_star = k * s ^ 2 ∧ s ^ 2 ≤ N_star ∧
        KA = s * K1 ∧ L_tilde_A = s * L1 ∧
        F2 * k = K1 ^ 2 + L1 ^ 2 ∧
        F2 * N_star + 8 * KA ^ 2 = s ^ 2 * (F2 * k + 8 * K1 ^ 2)) ∧
    (∀ s N_star : ℤ, 0 < N_star → s ^ 2 ∣ N_star →
      ((-s) ^ 2 ∣ N_star) ∧ (s ≠ 0) ∧
      (∀ k : ℤ, N_star = k * s ^ 2 → N_star = k * (-s) ^ 2) ∧
      (∀ k : ℤ, N_star = k * s ^ 2 → 2 ≤ k → 2 ≤ |s| → 2 * s ^ 2 ≤ N_star ∧ 8 ≤ N_star)) ∧
    (((3 : ℤ) ^ 2 ∣ (-9 : ℤ) ∧ ¬ ∃ k : ℤ, 1 ≤ k ∧ (-9 : ℤ) = k * 3 ^ 2) ∧
     ((3 : ℤ) ^ 2 ∣ (0 : ℤ) ∧ ¬ ∃ k : ℤ, 1 ≤ k ∧ (0 : ℤ) = k * 3 ^ 2) ∧
     ((25 : ℤ) * 17 = 20 ^ 2 + 5 ^ 2 ∧ (5 : ℤ) ∣ 20 ∧ (5 : ℤ) ∣ 5 ∧ ¬ ((5 : ℤ) ^ 2 ∣ 17)) ∧
     ((25 : ℤ) * 2873 = 247 ^ 2 + 104 ^ 2 ∧
       (13 : ℤ) ∣ 247 ∧ (13 : ℤ) ∣ 104 ∧
       IsCoprime ((13 : ℤ) ^ 2) 25 ∧
       (2873 : ℤ) = 17 * 13 ^ 2 ∧
       (25 : ℤ) * 17 = 19 ^ 2 + 8 ^ 2 ∧
       (25 : ℤ) * 2873 + 8 * 247 ^ 2 = 13 ^ 2 * ((25 : ℤ) * 17 + 8 * 19 ^ 2))) := by
  exact ⟨descomposicion_k_ge_uno_de_s_cuadrado,
         motor_1_unicidad_y_cota_multiplicativa,
         motor_2_descenso_norma_gaussiana_y_forma_H,
         motor_3_invarianza_signo_y_no_trivialidad,
         motor_4_necesidad_hipotesis_y_testigos_exactos⟩

#print axioms motor_1_unicidad_y_cota_multiplicativa
#print axioms motor_2_descenso_norma_gaussiana_y_forma_H
#print axioms motor_3_invarianza_signo_y_no_trivialidad
#print axioms motor_4_necesidad_hipotesis_y_testigos_exactos
#print axioms teorema_maestro_685

end CuadradosMagicos3x3.Nivel3.Seccion8_24.Verificado685
