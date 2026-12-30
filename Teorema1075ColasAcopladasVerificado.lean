import Teorema1075ColasAcopladas

namespace MILO.Teorema1075Verificado

open CuadradosMagicos3x3.Nivel3.Seccion8_70

/-!
# Teorema #1075 de MILO — Verificación ampliada con cuatro motores estructurales y Teorema Maestro

Construcción certificada sobre `Teorema1075ColasAcopladas`:
- **Motor 1 (`motor1_ley_escalon_k_y_cierre_borde_m4FGq_1075`):** ley paramétrica general para todo
  escalón `k : ℤ` (`a_r ≤ -k F G_q → a_q < -k F G_r ∧ 2 F² z² < (4 - k) G_q G_r`) y cierre
  incondicional del borde `a_r ≤ -4 F G_q` (es decir, `-4 F G_q < a_r` siempre en Subcaso B).
- **Motor 2 (`motor2_disjuncion_franja_estrecha_y_suma_acoplada_1075`):** bajo `a_r ≤ -3 F G_q`,
  prueba la disyunción estricta respecto a la franja estrecha `a_q ≤ -5 F G_r` de la Sección 8.67,
  el pinzamiento `-4 F G_q < a_r ≤ -3 F G_q`, y el corredor `-8 F G_q G_r < G_q a_q + G_r a_r < -6 F G_q G_r`.
- **Motor 3 (`motor3_techo_cuadrado_completado_176_en_cola_negativa_1075`):** acoplamiento directo
  con el techo cuadrático `176` de la Sección 8.66 en la región `-5 F G_r < a_q < -3 F G_r`:
  `(3 F G_r + 2 a_q)² < 49 (F G_r)²` y `16 (a_q + 2 F G_r)² + 32 (F G_r)² < 176 (F G_r)²`.
- **Motor 4 (`motor4_testigo_interior_y_necesidad_hipotesis_1075`):** testigo entero exacto
  `(G_q, G_r, F, z, a_q, a_r) = (1, 3, 1, 1, -13, -3)` verificando todas las hipótesis y
  conclusiones del Teorema #1075, más contraejemplos de necesidad de `hM_lo` y `z ≠ 0`.
-/

/-- **Motor 1**: Ley paramétrica para todo escalón `k : ℤ` y cierre incondicional `-4 F G_q < a_r`. -/
theorem motor1_ley_escalon_k_y_cierre_borde_m4FGq_1075
    (Gq Gr F z aq ar : ℤ)
    (hGq_pos : 0 < Gq) (hGr_pos : 0 < Gr) (hF_pos : 0 < F) (hz_ne : z ≠ 0)
    (hM_lo : -4 * F * (Gq * Gr) < Gq * aq + 2 * F ^ 3 * z ^ 2)
    (hB : Gq * aq - Gr * ar = -4 * F ^ 3 * z ^ 2) :
    (∀ k : ℤ, ar ≤ -k * F * Gq → aq < -k * F * Gr ∧ 2 * F ^ 2 * z ^ 2 < (4 - k) * (Gq * Gr)) ∧
    (-4 * F * Gq < ar) := by
  have hz2_pos : 0 < z ^ 2 := sq_pos_of_ne_zero hz_ne
  have h4F3_pos : 0 < 4 * F ^ 3 * z ^ 2 := by positivity
  have hstep : ∀ k : ℤ, ar ≤ -k * F * Gq → aq < -k * F * Gr ∧ 2 * F ^ 2 * z ^ 2 < (4 - k) * (Gq * Gr) := by
    intro k hark
    have hGrk : Gr * ar ≤ -k * F * (Gq * Gr) := by
      have := mul_le_mul_of_nonneg_left hark (le_of_lt hGr_pos); linarith
    have hGqk : Gq * aq < -k * F * (Gq * Gr) := by linarith
    have haq_lt : aq < -k * F * Gr := by nlinarith
    have h2F3_lt : 2 * F ^ 3 * z ^ 2 < (4 - k) * F * (Gq * Gr) := by linarith
    have h2Fz_lt : 2 * F ^ 2 * z ^ 2 < (4 - k) * (Gq * Gr) := by nlinarith [h2F3_lt, hF_pos]
    exact ⟨haq_lt, h2Fz_lt⟩
  refine ⟨hstep, ?_⟩
  by_contra hnot
  have hle : ar ≤ -4 * F * Gq := by linarith
  have hcontr := (hstep 4 hle).2
  have h2pos : 0 < 2 * F ^ 2 * z ^ 2 := by positivity
  linarith

/-- **Motor 2**: Disyunción estricta de la franja estrecha `a_q ≤ -5 F G_r`, pinzamiento de `a_r`
    y corredor `-8 F G_q G_r < G_q a_q + G_r a_r < -6 F G_q G_r`. -/
theorem motor2_disjuncion_franja_estrecha_y_suma_acoplada_1075
    (Gq Gr F z aq ar : ℤ)
    (hGq_pos : 0 < Gq) (hGr_pos : 0 < Gr) (hF_pos : 0 < F) (hz_ne : z ≠ 0)
    (hM_lo : -4 * F * (Gq * Gr) < Gq * aq + 2 * F ^ 3 * z ^ 2)
    (hB : Gq * aq - Gr * ar = -4 * F ^ 3 * z ^ 2)
    (har3 : ar ≤ -3 * F * Gq) :
    ¬ (aq ≤ -5 * F * Gr) ∧
    (-4 * F * Gq < ar) ∧
    (-8 * F * (Gq * Gr) < Gq * aq + Gr * ar ∧ Gq * aq + Gr * ar < -6 * F * (Gq * Gr)) := by
  have h1075 := (colas_acopladas_ar_negativo_subcaso_B Gq Gr F z aq ar
    hGq_pos hGr_pos hF_pos hz_ne hM_lo hB).2.2 har3
  have hlo_ar := (motor1_ley_escalon_k_y_cierre_borde_m4FGq_1075 Gq Gr F z aq ar
    hGq_pos hGr_pos hF_pos hz_ne hM_lo hB).2
  have hsum_eq : Gq * aq + Gr * ar = 2 * (Gq * aq + 2 * F ^ 3 * z ^ 2) := by linarith
  have hGr3 : Gr * ar ≤ -3 * F * (Gq * Gr) := by
    have := mul_le_mul_of_nonneg_left har3 (le_of_lt hGr_pos); linarith
  have hGq3 : Gq * aq < -3 * F * (Gq * Gr) := by nlinarith [h1075.2.2.2, hGq_pos]
  exact ⟨by linarith [h1075.2.2.1], hlo_ar, by linarith, by linarith⟩

/-- **Motor 3**: Enlace exacto con el techo cuadrático `176` de la Sección 8.66 sobre la región
    `-5 F G_r < a_q < -3 F G_r` impuesta por el Teorema #1075. -/
theorem motor3_techo_cuadrado_completado_176_en_cola_negativa_1075
    (Gq Gr F z aq ar : ℤ)
    (hGq_pos : 0 < Gq) (hGr_pos : 0 < Gr) (hF_pos : 0 < F) (hz_ne : z ≠ 0)
    (hM_lo : -4 * F * (Gq * Gr) < Gq * aq + 2 * F ^ 3 * z ^ 2)
    (hB : Gq * aq - Gr * ar = -4 * F ^ 3 * z ^ 2)
    (har3 : ar ≤ -3 * F * Gq) :
    (3 * F * Gr + 2 * aq) ^ 2 < 49 * (F * Gr) ^ 2 ∧
    16 * (aq + 2 * F * Gr) ^ 2 + 32 * (F * Gr) ^ 2 < 176 * (F * Gr) ^ 2 := by
  have h1075 := (colas_acopladas_ar_negativo_subcaso_B Gq Gr F z aq ar
    hGq_pos hGr_pos hF_pos hz_ne hM_lo hB).2.2 har3
  have haq_lo : -5 * F * Gr < aq := h1075.2.2.1
  have haq_hi : aq < -3 * F * Gr := h1075.2.2.2
  have hFG_pos : 0 < F * Gr := mul_pos hF_pos hGr_pos
  constructor
  · have h1 : -7 * (F * Gr) < 3 * F * Gr + 2 * aq := by linarith
    have h2 : 3 * F * Gr + 2 * aq < -3 * (F * Gr) := by linarith
    nlinarith
  · have h1 : -3 * (F * Gr) < aq + 2 * F * Gr := by linarith
    have h2 : aq + 2 * F * Gr < -(F * Gr) := by linarith
    nlinarith

/-- **Motor 4**: Testigo entero exacto `(1, 3, 1, 1, -13, -3)` en `a_r ≤ -3 F G_q` y
    contraejemplos probando la necesidad estricta de `hM_lo` y `z ≠ 0`. -/
theorem motor4_testigo_interior_y_necesidad_hipotesis_1075 :
    ((1 : ℤ) * (-13) - 3 * (-3) = -4 * 1 ^ 3 * 1 ^ 2 ∧
     -4 * (1 : ℤ) * (1 * 3) < 1 * (-13) + 2 * 1 ^ 3 * 1 ^ 2 ∧
     (-3 : ℤ) ≤ -3 * 1 * 1 ∧
     2 * (1 : ℤ) ^ 2 * 1 ^ 2 < 1 * 3 ∧
     -5 * (1 : ℤ) * 3 < -13 ∧ (-13 : ℤ) < -3 * 1 * 3) ∧
    ((1 : ℤ) * (-7) - 1 * (-3) = -4 * 1 ^ 3 * 1 ^ 2 ∧ (-3 : ℤ) ≤ -3 * 1 * 1 ∧ ¬ (-5 * (1 : ℤ) * 1 < -7)) ∧
    ((1 : ℤ) * 0 - 1 * 0 = -4 * 1 ^ 3 * 0 ^ 2 ∧ -4 * (1 : ℤ) * (1 * 1) < 1 * 0 + 2 * 1 ^ 3 * 0 ^ 2 ∧
     (0 : ℤ) ≤ 0 ∧ ¬ ((0 : ℤ) < 0)) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩⟩

/-- **Teorema Maestro #1075**: Conjunción certificada del Teorema #1075 y sus cuatro motores
    estructurales en Lean 4.36.0 + Mathlib. -/
theorem teorema_maestro_1075 :
    (∀ (Gq Gr F z aq ar : ℤ),
      0 < Gq → 0 < Gr → 0 < F → z ≠ 0 →
      -4 * F * (Gq * Gr) < Gq * aq + 2 * F ^ 3 * z ^ 2 →
      Gq * aq - Gr * ar = -4 * F ^ 3 * z ^ 2 →
      (ar ≤ 0 → aq < 0) ∧
      (ar ≤ -2 * F * Gq → aq < -2 * F * Gr) ∧
      (-4 * F * Gq < ar) ∧
      (ar ≤ -3 * F * Gq →
        2 * F ^ 2 * z ^ 2 < Gq * Gr ∧
        Gq * aq + 2 * F ^ 3 * z ^ 2 < 0 ∧
        -5 * F * Gr < aq ∧ aq < -3 * F * Gr ∧
        16 * (aq + 2 * F * Gr) ^ 2 + 32 * (F * Gr) ^ 2 < 176 * (F * Gr) ^ 2)) ∧
    ((1 : ℤ) * (-13) - 3 * (-3) = -4 * 1 ^ 3 * 1 ^ 2 ∧ -5 * (1 : ℤ) * 3 < -13 ∧ (-13 : ℤ) < -3 * 1 * 3) := by
  refine ⟨?_, motor4_testigo_interior_y_necesidad_hipotesis_1075.1.1,
          motor4_testigo_interior_y_necesidad_hipotesis_1075.1.2.2.2.2.1,
          motor4_testigo_interior_y_necesidad_hipotesis_1075.1.2.2.2.2.2⟩
  intro Gq Gr F z aq ar hGq hGr hF hz hM hB
  have h1075 := colas_acopladas_ar_negativo_subcaso_B Gq Gr F z aq ar hGq hGr hF hz hM hB
  have hm1 := (motor1_ley_escalon_k_y_cierre_borde_m4FGq_1075 Gq Gr F z aq ar hGq hGr hF hz hM hB).2
  refine ⟨h1075.1, h1075.2.1, hm1, ?_⟩
  intro har3
  have h3 := h1075.2.2 har3
  have hm3 := (motor3_techo_cuadrado_completado_176_en_cola_negativa_1075 Gq Gr F z aq ar hGq hGr hF hz hM hB har3).2
  exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, hm3⟩

#print axioms motor1_ley_escalon_k_y_cierre_borde_m4FGq_1075
#print axioms motor2_disjuncion_franja_estrecha_y_suma_acoplada_1075
#print axioms motor3_techo_cuadrado_completado_176_en_cola_negativa_1075
#print axioms motor4_testigo_interior_y_necesidad_hipotesis_1075
#print axioms teorema_maestro_1075

end MILO.Teorema1075Verificado
