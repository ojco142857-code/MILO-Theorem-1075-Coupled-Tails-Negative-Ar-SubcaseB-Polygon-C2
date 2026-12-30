# Teorema #1075 de MILO — Colas acopladas en la mitad negativa a_r ≤ 0 del polígono de Subcaso B en c = 2

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Identificador formal / Formal identifier:** `CuadradosMagicos3x3.Nivel3.Seccion8_70.colas_acopladas_ar_negativo_subcaso_B`  
**Fuente en MILO / MILO source:** `FORMAL_N3/PoligonoAcopladoSubcasoB_8_70.lean` (Sección 8.70, L57–L92)  
**Verificación formal / Formal verification:** Lean 4.36.0 + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar o `0` axiomas) + Python/SymPy exacto.

---

## Resumen en Español

En el problema del cuadrado mágico $3\times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, distintos y primitivos, con las ocho sumas mágicas iguales), los niveles $N_1$ ($\omega(E) = 1$) y $N_2$ ($\omega(E) = 2$) están cerrados en MILO. En el nivel $N_3$ ($\omega(E) = 3$, sector $c = 2$), la Sección 8.70 analiza el polígono bidimensional acoplado $(a_q, a_r)$ en el **Subcaso B**, regido por $G_q a_q - G_r a_r = -4 F^3 z^2$ y $-4 F G_q G_r < M_q$ con $M_q = G_q a_q + 2 F^3 z^2$.

### Enunciado del Teorema #1075

Sean $G_q, G_r, F, z, a_q, a_r \in \mathbb{Z}$ con $G_q, G_r, F > 0$, $z \neq 0$, $-4 F G_q G_r < G_q a_q + 2 F^3 z^2$ y $G_q a_q - G_r a_r = -4 F^3 z^2$. Entonces:
1. $a_r \le 0 \Longrightarrow a_q < 0$;
2. $a_r \le -2 F G_q \Longrightarrow a_q < -2 F G_r$;
3. $a_r \le -3 F G_q \Longrightarrow 2 F^2 z^2 < G_q G_r \;\land\; M_q < 0 \;\land\; -5 F G_r < a_q < -3 F G_r$.

En particular, toda la cola negativa $a_r \le -3 F G_q$ queda estrictamente disjunta de la franja estrecha $a_q \le -5 F G_r$ (Sección 8.67) y cae en la zona donde el cuadrado completado de la Sección 8.66 impone el techo cuadrático $176$.

### Cuatro motores estructurales certificados

1. **Motor 1 (`motor1_ley_escalon_k_y_cierre_borde_m4FGq_1075`):** ley paramétrica general para todo escalón $k \in \mathbb{Z}$ ($a_r \le -k F G_q \Rightarrow a_q < -k F G_r \land 2 F^2 z^2 < (4 - k) G_q G_r$) y cierre incondicional del borde $-4 F G_q < a_r$.
2. **Motor 2 (`motor2_disjuncion_franja_estrecha_y_suma_acoplada_1075`):** certifica la disyunción estricta $\neg(a_q \le -5 F G_r)$, el pinzamiento $-4 F G_q < a_r \le -3 F G_q$ y el corredor $-8 F G_q G_r < G_q a_q + G_r a_r < -6 F G_q G_r$.
3. **Motor 3 (`motor3_techo_cuadrado_completado_176_en_cola_negativa_1075`):** demuestra $(3 F G_r + 2 a_q)^2 < 49 (F G_r)^2$ y el techo exacto $16 (a_q + 2 F G_r)^2 + 32 (F G_r)^2 < 176 (F G_r)^2$ en toda la cola $a_r \le -3 F G_q$.
4. **Motor 4 (`motor4_testigo_interior_y_necesidad_hipotesis_1075`):** certifica el testigo interior exacto $(G_q, G_r, F, z, a_q, a_r) = (1, 3, 1, 1, -13, -3)$ y contraejemplos de necesidad estricta para `hM_lo` y $z \neq 0$.

### Delimitación honesta del alcance

El Teorema #1075 y sus motores cierran incondicionalmente el borde $a_r \le -4 F G_q$ y confinan la cola $a_r \le -3 F G_q$ al corredor $-5 F G_r < a_q < -3 F G_r$ con $M_q < 0$ y $2 F^2 z^2 < G_q G_r$ en el Subcaso B de $c = 2$. No cierran por sí solos la parte restante del polígono $(a_q, a_r)$, ni el cierre global de $N_3$, ni el problema general $9/9$ con $\omega(E) \ge 4$.

---

## English Summary

In the strictly positive $3\times 3$ magic square of squares problem ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, nine distinct primitive squares with all eight magic sums equal), levels $N_1$ ($\omega(E) = 1$) and $N_2$ ($\omega(E) = 2$) are closed in MILO. At level $N_3$ ($\omega(E) = 3$, sector $c = 2$, Subcase B, Section 8.70), **Theorem #1075** (`colas_acopladas_ar_negativo_subcaso_B`) governs the negative half $a_r \le 0$ of the coupled 2D polygon $G_q a_q - G_r a_r = -4 F^3 z^2$ under $-4 F G_q G_r < M_q$: it proves $a_r \le 0 \Rightarrow a_q < 0$, $a_r \le -2 F G_q \Rightarrow a_q < -2 F G_r$, and for $a_r \le -3 F G_q$, $2 F^2 z^2 < G_q G_r$, $M_q < 0$, and $-5 F G_r < a_q < -3 F G_r$.

The verified package extends Theorem #1075 with four formally certified engines in Lean 4.36.0 + Mathlib: the general step-$k$ law with unconditional exclusion of $a_r \le -4 F G_q$; strict separation from the narrow strip $a_q \le -5 F G_r$ and the sum corridor $(-8, -6) F G_q G_r$; direct coupling to the completed-square ceiling $176$; and exact interior and necessity witnesses.

---

## Contenido del paquete (12 archivos canónicos)

| Archivo | Descripción |
|---|---|
| `Articulo_Cientifico_Teorema_1075.pdf` / `.tex` | Artículo científico autocontenido (A4, márgenes 2.5 cm, `ALL_OK=True`). |
| `Demostracion_Completa_Teorema_1075.pdf` / `.tex` | Demostración completa paso a paso (A4, márgenes 2.5 cm, `ALL_OK=True`). |
| `Teorema1075ColasAcopladas.lean` | Extracto puro del Teorema #1075 (`0 sorry`, axiomas estándar). |
| `Teorema1075ColasAcopladasVerificado.lean` | Módulo Lake con los 4 motores estructurales y Teorema Maestro. |
| `VERIFICACION_FINAL_LEAN.txt` | Resumen de certificación formal Lean 4 + Python/SymPy + MiKTeX. |
| `verificacion_lean_registro.txt` | Registro íntegro de compilación serial en Lean 4.36.0. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Configuración reproducible de Lake para Lean 4.36.0 + Mathlib. |
| `README.md` | Documentación científica bilingüe (Español / English). |
