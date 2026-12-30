import Lean.Elab.Tactic.Omega
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

namespace CuadradosMagicos3x3.Nivel3.Seccion8_24

/-!
# Teorema #685 de MILO (`descomposicion_k_ge_uno_de_s_cuadrado`)

Extracto autocontenido del Teorema `#685` del Índice Maestro de MILO, procedente de
`FORMAL_N3/AuditoriaSeccion8_24_Reciproco.lean` (Sección 8.24, líneas 54–75).

Demuestra que todo divisor cuadrado `s^2 ∣ N_star` de un entero positivo `N_star > 0`
induce la descomposición multiplicativa `N_star = k * s^2` con cociente entero `k ≥ 1`
y cota inferior `s^2 ≤ N_star`.
-/

/-- Cota de un divisor cuadrado de un entero positivo. -/
theorem cota_inferior_N_star_de_s_cuadrado
    (s N_star : ℤ)
    (hN_pos : 0 < N_star)
    (hs2_N : s ^ 2 ∣ N_star) :
    s ^ 2 ≤ N_star :=
  Int.le_of_dvd hN_pos hs2_N

/-- **Teorema #685 de MILO (`descomposicion_k_ge_uno_de_s_cuadrado`)**:
    Si `0 < N_star` y `s ^ 2 ∣ N_star`, entonces existe `k : ℤ` con `1 ≤ k`,
    `N_star = k * s ^ 2` y `s ^ 2 ≤ N_star`. -/
theorem descomposicion_k_ge_uno_de_s_cuadrado
    (s N_star : ℤ) (hN_pos : 0 < N_star) (hs2_N : s ^ 2 ∣ N_star) :
    ∃ k : ℤ, 1 ≤ k ∧ N_star = k * s ^ 2 ∧ s ^ 2 ≤ N_star := by
  have hbound := cota_inferior_N_star_de_s_cuadrado s N_star hN_pos hs2_N
  obtain ⟨k, hk⟩ := hs2_N
  have hprod : 0 < k * s ^ 2 := by
    rw [mul_comm k, ← hk]
    exact hN_pos
  have hk_pos := pos_of_mul_pos_left hprod (sq_nonneg s)
  have hk_ge : 1 ≤ k := by omega
  exact ⟨k, hk_ge, hk.trans (mul_comm _ _), hbound⟩

#print axioms descomposicion_k_ge_uno_de_s_cuadrado

end CuadradosMagicos3x3.Nivel3.Seccion8_24
