import TfgLean.Basic
import TfgLean.Linear

namespace CodingTheory

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
variable {n : ℕ}


/- Theorem 2.1.1 Bq (n, d) ≤ Aq (n, d) and
  Bq (n, d) is a nonnegative integer power of q-/
/-- Teorema 2.1.1: el máximo de los códigos lineales no supera
    el máximo de los códigos generales. -/
theorem Bq_le_Aq (d : ℕ) :
    Bq (𝔽 := 𝔽) (n := n) d ≤ Aq (𝔽 := 𝔽) (n := n) d := by
  classical
  unfold Bq Aq
  apply Finset.sup_le
  intro C hC
  apply Finset.le_sup
  exact admissibleLinearCodes_subset_admissibleCodes
    (𝔽 := 𝔽) (n := n) d hC

/- Tendria que venir de la definicion
Tendria que usar que es un codigo lineal
Que Bq es un codigo lineal → entonces, Bq es potencia de q -/
/- Intentar separarlo en modulos -/
/-- Teorema 2.1.1: Bq(n,d) es una potencia de q. -/
theorem Bq_is_power_of_q (d : ℕ) :
    ∃ k : ℕ, Bq (𝔽 := 𝔽) (n := n) d = Fintype.card 𝔽 ^ k := by
  classical

  -- El máximo Bq se alcanza en algún código lineal admisible.
  obtain ⟨C, hCmem, hCcard⟩ :=
    exists_admissibleLinearCode_card_eq_Bq (𝔽 := 𝔽) (n := n) d

  -- Ese código es lineal.
  have hlin : IsLinearCode C := by
    unfold admissibleLinearCodes at hCmem
    exact (Finset.mem_filter.mp hCmem).2

  -- Por ser lineal, C es el conjunto subyacente de un subespacio M.
  rcases hlin with ⟨M, hM⟩

  -- C y M tienen el mismo cardinal.
  have hcardM : C.card = Fintype.card M := by
    /-Toma todos los elementos de M, los convierte a Word 𝔽 n
    y comprueba con ext x que el conjunto resultante es C usando hM.-/
    have himage :
        (Finset.univ : Finset M).image (fun x : M => (x : Word 𝔽 n)) = C := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨y, -, rfl⟩
        exact (hM y).mpr y.property
      · intro hx
        rw [Finset.mem_image]
        exact ⟨⟨x, (hM x).mp hx⟩, Finset.mem_univ _, rfl⟩

    calc
      C.card = ((Finset.univ : Finset M).image
          (fun x : M => (x : Word 𝔽 n))).card := by
        rw [himage]
      _ = (Finset.univ : Finset M).card := by
        exact Finset.card_image_of_injective
          (s := Finset.univ)
          (f := fun x : M => (x : Word 𝔽 n))
          (fun a b h => Subtype.ext h)
      _ = Fintype.card M := by simp

  -- Todo espacio vectorial finito sobre 𝔽 tiene cardinal |𝔽| ^ dim.
  refine ⟨Module.finrank 𝔽 M, ?_⟩ /- dimensión de un espacio vectorial dim_F(M) = k-/
  rw [← hCcard]
  calc
    C.card = Fintype.card M := hcardM
    _ = Fintype.card 𝔽 ^ Module.finrank 𝔽 M := by
      exact (Module.card_eq_pow_finrank (K := 𝔽) (V := M))



/- Theorem 2.1.2 Let d > 1. Then:
(i) Aq (n, d) ≤ Aq (n − 1, d − 1) and Bq (n, d) ≤ Bq (n − 1, d − 1), and
(ii) if d is even, A2(n, d) = A2(n − 1, d − 1) and
      B2(n, d) = B2(n − 1, d − 1).
Furthermore:
(iii) if d is even and M = A2(n, d), then there exists a binary
      (n, M, d) code such that all codewords have even weight and
      the distance between all pairs of codewords is also even. -/

/- Theorem 2.1.2 (i) -/
/-- Aq(n,d) ≤ Aq(n-1,d-1), para d > 1. -/
theorem Aq_nd_le_Aq_n1d1 (d : ℕ) (hd : 1 < d) (hn : 0 < n) :
    Aq (𝔽 := 𝔽) (n := n) d ≤ Aq (𝔽 := 𝔽) (n := n - 1) (d - 1) := by
  sorry

/-- Bq(n,d) ≤ Bq(n-1,d-1), para d > 1. -/
theorem Bq_nd_le_Bq_n1d1 (d : ℕ) (hd : 1 < d) (hn : 0 < n) :
    Bq (𝔽 := 𝔽) (n := n) d ≤ Bq (𝔽 := 𝔽) (n := n - 1) (d - 1) := by
  sorry

/-- Theorem 2.1.2 (ii): if d is even, A2(n, d) = A2(n − 1, d − 1) -/
theorem A2_nd_eq_A2_n1d1 (d : ℕ)
    (hd : Even d) (hd1 : 1 < d) (hn : 0 < n) :
    Aq (𝔽 := ZMod 2) (n := n) d =
    Aq (𝔽 := ZMod 2) (n := n - 1) (d - 1) := by
  sorry

/-- Theorem 2.1.2 (ii): if d is even, B2(n, d) = B2(n − 1, d − 1) -/
theorem B2_nd_eq_B2_n1d1 (d : ℕ)
    (hd : Even d) (hd1 : 1 < d) (hn : 0 < n) :
    Bq (𝔽 := ZMod 2) (n := n) d =
    Bq (𝔽 := ZMod 2) (n := n - 1) (d - 1) := by
  sorry

/-- Theorem 2.1.2 (iii): if d is even and M = A2(n, d)
    exists a binary (n, M, d) weight and distance even.-/
theorem exists_even_binary_code (d : ℕ)
    (hd : Even d) (hd1 : 1 < d) (hdn : d ≤ n) :
    ∃ C : Code (ZMod 2) n,
      C.card = Aq (𝔽 := ZMod 2) (n := n) d ∧
      HasDistanceAtLeast C d ∧
      HasEvenWeight C ∧
      HasEvenDistances C := by
  sorry



/- Theorem 2.1.5 Aq (n, n) = Bq (n, n) = q -/
theorem Aq_nn_eq_Bq_nn_eq_q :
    Aq (𝔽 := 𝔽) (n := n) n = Fintype.card 𝔽 ∧
    Bq (𝔽 := 𝔽) (n := n) n = Fintype.card 𝔽 := by
  sorry



/- Theorem 2.1.6:
  Aq (n, d) ≤ q * Aq (n − 1, d) and Bq (n, d) ≤ q * Bq (n − 1, d).-/

/-- Aq(n,d) ≤ q * Aq(n-1,d). -/
theorem Aq_nd_le_q_mul_Aq_n1d (d : ℕ) (hn : 0 < n) :
    Aq (𝔽 := 𝔽) (n := n) d ≤
    Fintype.card 𝔽 * Aq (𝔽 := 𝔽) (n := n - 1) d := by
  sorry

/-- Bq(n,d) ≤ q * Bq(n-1,d). -/
theorem Bq_nd_le_q_mul_Bq_n1d (d : ℕ) (hn : 0 < n) :
    Bq (𝔽 := 𝔽) (n := n) d ≤
    Fintype.card 𝔽 * Bq (𝔽 := 𝔽) (n := n - 1) d := by
  sorry



/- Theorem 2.4.1 (Singleton Bound) For d ≤ n,
  Aq (n, d) ≤ q n−d+1.
  Furthermore if an [n, k, d] linear code over Fq exists,
  then k ≤ n − d + 1. -/
 /-theorem Singleton_Bound (d : ℕ) (hn : d ≤ n)-/

/-- Theorem 2.4.1: Singleton Bound Aq. -/
theorem Singleton_Aq (d : ℕ) (hd : d ≤ n) :
    Aq (𝔽 := 𝔽) (n := n) d ≤ Fintype.card 𝔽 ^ (n - d + 1) := by
  sorry

/-- Singleton Bound Bq -/
theorem Singleton_Bq (d : ℕ) (hd : d ≤ n) :
    Bq (𝔽 := 𝔽) (n := n) d ≤
    Fintype.card 𝔽 ^ (n - d + 1) := by
  calc
    Bq (𝔽 := 𝔽) (n := n) d ≤
        Aq (𝔽 := 𝔽) (n := n) d := by
          exact Bq_le_Aq (𝔽 := 𝔽) (n := n) d
    _ ≤ Fintype.card 𝔽 ^ (n - d + 1) := by
          exact Singleton_Aq (𝔽 := 𝔽) (n := n) d hd

/-- Singleton Bound: d < n -/
theorem Singleton_dimension (d k : ℕ) (hd : d ≤ n)
    (hcode : Bq (𝔽 := 𝔽) (n := n) d = Fintype.card 𝔽 ^ k) :
    k ≤ n - d + 1 := by
  sorry

/-
  Proof: The second statement follows from the first
  by Theorem 2.1.1. Recall that Aq (n, n) = q
  by Theorem 2.1.5 yielding the bound when d = n.
  Now assume that d < n.
  By Theorem 2.1.6 Aq (n, d) ≤ q Aq (n − 1, d).
  Inductively we have that Aq (n, d) ≤ q n−d Aq (d, d).
  Since Aq (d, d) = q, Aq (n, d) ≤ q n−d+1. -/



end CodingTheory
