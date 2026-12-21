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
/-- Un código es lineal si su conjunto de palabras
    coincide con el conjunto subyacente de un Submodule. -/
def IsLinearCode (C : Code 𝔽 n) : Prop :=
  ∃ M : Submodule 𝔽 (Word 𝔽 n),
    ∀ x, x ∈ C ↔ x ∈ M
/-Utilitzar definicion de subespai vectorial o subconjunt,
  utilitzarlo en modul-/

/- Un código lineal es un subespacio vectorial de 𝔽ⁿ.
    Lo expresamos como cierre respecto a suma y producto escalar. -/
/-def IsLinearCode (C : Code 𝔽 n) : Prop :=
  (0 ∈ C) ∧
  (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧
  (∀ a : 𝔽, ∀ x ∈ C, a • x ∈ C)-/

/-- Un subcódigo lineal: un subcódigo que también es lineal. -/
def IsLinearSubcode (C₁ C₂ : Code 𝔽 n) : Prop :=
  IsSubcode C₁ C₂ ∧ IsLinearCode C₁


/-- Códigos lineales con distancia mínima al menos d. -/
noncomputable def admissibleLinearCodes (d : ℕ) : Finset (Code 𝔽 n) := by
  classical
  exact (admissibleCodes (𝔽 := 𝔽) (n := n) d).filter
    (fun C => IsLinearCode C)

/-Lema auxiliar que ALC ∈ admissible codes
Llavors, qualsevol codi considerat per Bq estaria admissible code (Aq) -/
/-- Todo código lineal admisible también es un código admisible. -/
lemma admissibleLinearCodes_subset_admissibleCodes (d : ℕ) :
    admissibleLinearCodes (𝔽 := 𝔽) (n := n) d ⊆
    admissibleCodes (𝔽 := 𝔽) (n := n) d := by
  classical
  exact Finset.filter_subset _ _
  /-ALC de una d y una n, definir que es un subconjunt de AC-/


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
/-- Para un código lineal, la distancia mínima coincide
    con el peso mínimo de sus palabras no nulas. -/
theorem minimum_distance_eq_minimum_weight
    (C : Code 𝔽 n) (hC : IsLinearCode C) :
    minimum_distance C = minimum_weight C := by
  classical
  rcases hC with ⟨M, hM⟩

  -- Conjuntos de distancias y pesos son iguales
  have hsets :
      {d : ℕ | ∃ x ∈ C, ∃ y ∈ C,
        x ≠ y ∧ hamming_distance x y = d} =
      {w : ℕ | ∃ x ∈ C,
        x ≠ 0 ∧ hamming_weight x = w} := by

    -- k ∈ left ↔ k ∈ right
    ext k
    simp only [Set.mem_ofPred_eq] /- convierte k ∈ {d | P d} en P k, para ver directamente las condiciones ∃ x ∈ C, ... -/
    constructor

    -- Distance → Weight
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩

      -- La diferencia x - y pertenece al código y no es cero.
      refine ⟨x - y, ?_, sub_ne_zero.mpr hxy, ?_⟩
      · rw [hM] at hx hy ⊢
        exact M.sub_mem hx hy
      rw [hamming_distance_eq_weight_sub]

    -- Weight → Distance
    · rintro ⟨x, hx, hx0, rfl⟩

      -- Consideramos la distancia entre x y el vector cero.
      refine ⟨x, hx, 0, ?_, hx0, ?_⟩
      · rw [hM] at hx ⊢
        exact M.zero_mem
      rw [hamming_distance_eq_weight_sub, sub_zero]

  change
    sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C,
      x ≠ y ∧ hamming_distance x y = d} =
    sInf {w : ℕ | ∃ x ∈ C,
      x ≠ 0 ∧ hamming_weight x = w}

  rw [hsets]


/-- El código {0} es lineal y admisible. -/
lemma zero_mem_admissibleLinearCodes (d : ℕ) :
    ({0} : Code 𝔽 n) ∈ admissibleLinearCodes (𝔽 := 𝔽) (n := n) d := by
  classical
  simp only [admissibleLinearCodes, admissibleCodes, allCodes,
    Finset.mem_filter, Finset.mem_powerset]
  refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · exact ⟨⊥, fun x => by simp [Submodule.mem_bot]⟩

/- Lema para Bq_is_power_of_q -/
/-- Existe un código lineal admisible cuyo cardinal es Bq. -/
lemma exists_admissibleLinearCode_card_eq_Bq (d : ℕ) :
    ∃ C ∈ admissibleLinearCodes (𝔽 := 𝔽) (n := n) d,
      C.card = Bq (𝔽 := 𝔽) (n := n) d := by
  classical
  unfold Bq
  have hne : (admissibleLinearCodes (𝔽 := 𝔽) (n := n) d).Nonempty :=
    ⟨{0}, zero_mem_admissibleLinearCodes d⟩
  obtain ⟨C, hCS, hCmax⟩ :=
    Finset.exists_mem_eq_sup (admissibleLinearCodes (𝔽 := 𝔽) (n := n) d) hne
      (fun C => C.card)
  exact ⟨C, hCS, hCmax.symm⟩

end CodingTheory
