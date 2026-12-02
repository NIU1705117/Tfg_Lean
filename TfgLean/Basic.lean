import Mathlib
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Basic
import Mathlib.Topology.MetricSpace.Infsep

namespace CodingTheory

variable (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
variable (n : ℕ)



/-- Palabra de longitud n sobre 𝔽. -/
abbrev Word := Fin n → 𝔽

/-- Código: conjunto finito de palabras de longitud n. -/
abbrev Code := Finset (Word 𝔽 n)

variable {𝔽 n}

/-- Distancia de Hamming (la de Mathlib). -/
def hamming_distance (x y : Word 𝔽 n) : ℕ := hammingDist x y

/-- Peso de Hamming: número de coordenadas distintas de cero. -/
def hamming_weight (x : Word 𝔽 n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card

/-- Todas las palabras del código tienen peso par. -/
def HasEvenWeight (C : Code (ZMod 2) n) : Prop :=
  ∀ x ∈ C, Even (hamming_weight x)

/-- Las distancias entre todas las palabras del código son pares. -/
def HasEvenDistances (C : Code (ZMod 2) n) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, Even (hamming_distance x y)

/-- Coincide con el número de posiciones en las que difieren. -/
lemma hamming_distance_eq_card (x y : Word 𝔽 n) :
    hamming_distance x y =
    (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card := rfl

/-- Distancia mínima: valor menor de las distancias entre palabras distintas. -/
noncomputable def minimum_distance (C : Code 𝔽 n) : ℕ :=
  sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hamming_distance x y = d}

/-- Distancia mínima >= 0 -/
lemma min_dist_ge_zero (C : Code 𝔽 n) : 0 ≤ minimum_distance C :=
  Nat.zero_le _

/-- La distancia de Hamming entre dos palabras es como máximo n. -/
lemma hamming_distance_le_n (x y : Word 𝔽 n) :
    hamming_distance x y ≤ n := by
  rw [hamming_distance_eq_card]
  calc
    (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card
        ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := Finset.card_fin n



/-- Todas las palabras distintas de un código están a distancia
    al menos d. -/
def HasDistanceAtLeast (C : Code 𝔽 n) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
    d ≤ hamming_distance x y

/-Max nombre de paraules codi que pot arribar a tenir-/
/-- Todos los códigos posibles de longitud n. -/
def allCodes : Finset (Code 𝔽 n) :=
  Finset.univ.powerset

/-Noncomputable: el resultado está matemáticamente definido,
  pero Lean no dispone necesariamente de un algoritmo ejecutable
  para calcularlo.-/
/-- Códigos que cumplen la distancia mínima d. -/
noncomputable def admissibleCodes (d : ℕ) : Finset (Code 𝔽 n) := by
  classical
  exact (allCodes (𝔽 := 𝔽) (n := n)).filter
    (fun C => HasDistanceAtLeast C d)

/-- A_q(n,d): máximo tamaño de un código con distancia
    mínima al menos d. -/
noncomputable def Aq (d : ℕ) : ℕ := by
  exact (admissibleCodes (𝔽 := 𝔽) (n := n) d).sup
    (fun C => C.card)

/-- A_q(n,d) es no negativo. (Aq >= 0) -/
lemma Aq_nonnegative (d : ℕ) :
    0 ≤ Aq (𝔽 := 𝔽) (n := n) d :=
  Nat.zero_le _


/- Aq(n,d) <= q^n-/
/-- El número máximo de palabras no puede superar
    el número total de palabras de longitud n. -/
theorem Aq_le_q_pow_n (d : ℕ) :
    Aq (𝔽 := 𝔽) (n := n) d ≤ Fintype.card 𝔽 ^ n := by
  sorry


/-- Puncturing: borra la coordenada i de una palabra. -/
def puncture (i : Fin (n + 1)) (x : Word 𝔽 (n + 1)) : Word 𝔽 n :=
  fun j => x (i.succAbove j)

/-Definir subcodi: subconjunt-/
/-- Código punctured en la coordenada i. -/
def punctureCode (i : Fin (n + 1)) (C : Code 𝔽 (n + 1)) : Code 𝔽 n :=
  C.image (puncture i)

/-- Subcódigo de C con valor a en la última coordenada. -/
def subcodeAt (C : Code 𝔽 (n + 1)) (a : 𝔽) : Code 𝔽 (n + 1) :=
  C.filter (fun x => x (Fin.last n) = a)

/-- Subcódigo: C₁ ⊆ C₂. -/
def IsSubcode (C₁ C₂ : Code 𝔽 n) : Prop := C₁ ⊆ C₂

end CodingTheory
