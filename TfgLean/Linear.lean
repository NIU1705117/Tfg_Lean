import TfgLean.Basic

namespace CodingTheory

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n : ℕ}



/-- Extensión con bit de paridad global. -/
def parityExtend (x : Word 𝔽 n) : Word 𝔽 (n + 1) :=
  Fin.snoc (α := fun _ => 𝔽) x (∑ i, x i)

def parityExtendCode (C : Code 𝔽 n) : Code 𝔽 (n + 1) :=
  C.image parityExtend

/-Subespai vectorial-/
/-Codi lineal: sha de definir com espai vectorial,
pero lean utilitza un englobe mas grande, estructura de modul-/
/-- Un código lineal es un subespacio vectorial de 𝔽ⁿ.
    Lo expresamos como cierre respecto a suma y producto escalar. -/
def IsLinearCode (C : Code 𝔽 n) : Prop :=
  (0 ∈ C) ∧
  (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧
  (∀ a : 𝔽, ∀ x ∈ C, a • x ∈ C)
/-Utilitzar definicion de subespai vectorial o subconjunt, utilitzarlo en modul-/

/-- Un subcódigo lineal: un subcódigo que también es lineal. -/
def IsLinearSubcode (C₁ C₂ : Code 𝔽 n) : Prop :=
  IsSubcode C₁ C₂ ∧ IsLinearCode C₁



/-- Códigos lineales con distancia mínima al menos d. -/
noncomputable def admissibleLinearCodes (d : ℕ) : Finset (Code 𝔽 n) := by
  classical
  exact (admissibleCodes (𝔽 := 𝔽) (n := n) d).filter
    (fun C => IsLinearCode C)

/-- B_q(n,d): máximo tamaño de un código lineal con distancia
    mínima al menos d. -/
noncomputable def Bq (d : ℕ) : ℕ := by
  classical
  exact (admissibleLinearCodes (𝔽 := 𝔽) (n := n) d).sup
    (fun C => C.card)

/-- B_q(n,d) es no negativo. -/
lemma Bq_nonnegative (d : ℕ) :
    0 ≤ Bq (𝔽 := 𝔽) (n := n) d :=
  Nat.zero_le _


  /-demostrar que la distancia minima es igual al pes minim (lineal)
  definir pes minim al basic-/
  /-Theorem 1.4.2 If x, y ∈ Fn
q , then d(x, y) = wt(x − y). If C is a linear code, the minimum
distance d is the same as the minimum weight of the nonzero codewords of C.-/


end CodingTheory
