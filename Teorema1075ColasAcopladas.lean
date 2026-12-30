import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CuadradosMagicos3x3.Nivel3.Seccion8_70

/-!
# Teorema #1075 de MILO (`colas_acopladas_ar_negativo_subcaso_B`)

Extracto autocontenido de `FORMAL_N3/PoligonoAcopladoSubcasoB_8_70.lean`
(Sección 8.70, líneas 57–92).

Acoplamiento en la mitad negativa `a_r ≤ 0` del polígono bidimensional `(a_q, a_r)` en
Subcaso B de `c = 2`:
- `a_r ≤ 0 ⇒ a_q < 0`;
- `a_r ≤ -2 F G_q ⇒ a_q < -2 F G_r`;
- `a_r ≤ -3 F G_q ⇒ 2 F^2 z^2 < G_q G_r ∧ M_q < 0 ∧ -5 F G_r < a_q < -3 F G_r`.
-/

theorem colas_acopladas_ar_negativo_subcaso_B
    (Gq Gr F z aq ar : ℤ)
    (hGq_pos : 0 < Gq) (hGr_pos : 0 < Gr) (hF_pos : 0 < F) (hz_ne : z ≠ 0)
    (hM_lo : -4 * F * (Gq * Gr) < Gq * aq + 2 * F ^ 3 * z ^ 2)
    (hB : Gq * aq - Gr * ar = -4 * F ^ 3 * z ^ 2) :
    (ar ≤ 0 → aq < 0) ∧
    (ar ≤ -2 * F * Gq → aq < -2 * F * Gr) ∧
    (ar ≤ -3 * F * Gq →
      2 * F ^ 2 * z ^ 2 < Gq * Gr ∧
      Gq * aq + 2 * F ^ 3 * z ^ 2 < 0 ∧
      -5 * F * Gr < aq ∧ aq < -3 * F * Gr) := by
  have hz2_pos : 0 < z ^ 2 := sq_pos_of_ne_zero hz_ne
  have h4F3_pos : 0 < 4 * F ^ 3 * z ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro har0
    have hGr0 : Gr * ar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hGr_pos) har0
    have hGq_neg : Gq * aq < 0 := by linarith
    nlinarith
  · intro har2
    have hGr2 : Gr * ar ≤ -2 * F * (Gq * Gr) := by
      have := mul_le_mul_of_nonneg_left har2 (le_of_lt hGr_pos); linarith
    have hGq2 : Gq * aq < -2 * F * (Gq * Gr) := by linarith
    nlinarith
  · intro har3
    have hGr3 : Gr * ar ≤ -3 * F * (Gq * Gr) := by
      have := mul_le_mul_of_nonneg_left har3 (le_of_lt hGr_pos); linarith
    have hM_eq : Gq * aq + 2 * F ^ 3 * z ^ 2 = Gr * ar - 2 * F ^ 3 * z ^ 2 := by linarith
    have h2F3_lt : 2 * F ^ 3 * z ^ 2 < F * (Gq * Gr) := by linarith
    have h2Fz_lt : 2 * F ^ 2 * z ^ 2 < Gq * Gr := by nlinarith [h2F3_lt, hF_pos]
    have hM_neg : Gq * aq + 2 * F ^ 3 * z ^ 2 < 0 := by
      have h2F3_pos : 0 < 2 * F ^ 3 * z ^ 2 := by positivity
      have hFG_pos : 0 < F * (Gq * Gr) := by positivity
      linarith
    have hGq_lo : -5 * F * (Gq * Gr) < Gq * aq := by linarith
    have hGq_hi : Gq * aq < -3 * F * (Gq * Gr) := by linarith
    exact ⟨h2Fz_lt, hM_neg, by nlinarith, by nlinarith⟩

#print axioms colas_acopladas_ar_negativo_subcaso_B

end CuadradosMagicos3x3.Nivel3.Seccion8_70
