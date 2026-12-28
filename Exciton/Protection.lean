module

public import Exciton.Levels
public import Exciton.Vacua

/-! Contraction of off-diagonal ground transitions for finite blocks. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P F H R : Op I} {n m k : ℕ} {s t u M : ℝ} {x y z : I} {p : Bool}
    {f : Op I →ₗ[ℂ] ℂ} {S : I → Prop}


open Filter Topology

theorem Deep.erase_cost (hm : Deep K f M) (hg : ∀ x, Covered K x) (he : Ends K f)
    {a : ℝ} (h : Cost K 0 A a) : f A = 0 := by
  have ht (l : ℕ) : Deep K f (M*(3/4)^l) := by
    induction l with
    | zero => simpa using hm
    | succ l ih =>
      rw [pow_succ,← mul_assoc]
      exact ih.recover he hg
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul M).mul_const a
  rw [mul_zero,zero_mul] at hl
  exact norm_le_zero_iff.mp (ge_of_tendsto hl (.of_forall fun l => (ht l).eval h))

theorem Deep.erase (hm : Deep K f M) (hg : ∀ x, Covered K x) (he : Ends K f) (A : Op I) : f A = 0 := by
  have ht (i j : Finset I) : f (dot i j) = 0 := by
    obtain ⟨_,h⟩ := dot_cost K i j
    exact hm.erase_cost hg he h
  have hh : A = ∑ i, ∑ j, A i j • dot i j := by
    ext; simp [Matrix.sum_apply,dot,Matrix.single_apply,ite_and]
  rw [hh]
  simp [map_sum,ht]


variable {J : Type} [Fintype J] [DecidableEq J] {V : Matrix J (Finset I) ℂ}
    {e : J → ℝ} {i j : J}
theorem Protected.separate (h : (-K).IsHermitian) (hg : Protected K) (hv : V * Vᴴ = 1)
    (ht : Through V (diagonal fun i => (e i:ℂ)) K)
    (hi : -(1/2000:ℝ) ≤ e i + bottom h) (hj : -(1/2000:ℝ) ≤ e j + bottom h) : i = j := by
  by_contra hn
  let L := K + bottom h • (1:Op I)
  have hK : K.IsHermitian := by simpa only [neg_neg] using h.neg
  have hL : L.IsHermitian := hK.add (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hl : Through V (diagonal fun i => ((e i+bottom h:ℝ):ℂ)) L := by
    have hx := ht.add ((Through.one (V := V)).real (bottom h))
    convert hx using 1
    ext i j
    by_cases hij : i = j <;> simp [hij,Complex.real_smul]
  have he := outside hL hv hl hn hi hj
  obtain ⟨_,hm⟩ := make_deep h (transition V i j)
  let X : Mat J := Matrix.single i j 1
  have hz := hm.erase (hg _) he (Vᴴ * X * V)
  rw [transition_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,one_mul,Matrix.mul_assoc,
    hv,mul_one] at hz
  simp [X] at hz


theorem Protected.simple (h : (-K).IsHermitian) (hg : Protected K) :
    Isolated h (1/2000) := by
  let W := h.eigenvectorUnitary.val
  let D := diagonal fun i => (h.eigenvalues i:ℂ)
  have hl : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hh : -K = W * D * Wᴴ := h.spectral_theorem
  have hi : Through Wᴴ D (-K) := by
    rw [Through,hh,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,one_mul]
  have hj : Through Wᴴ (diagonal fun i => ((-h.eigenvalues i:ℝ):ℂ)) K := by
    simpa only [D,neg_neg,← diagonal_neg,Pi.neg_def,Complex.ofReal_neg] using hi.neg
  intro i j hx hy
  apply Protected.separate (i := i) (j := j) (V:=Wᴴ) h hg (by rwa [conjTranspose_conjTranspose]) hj
    <;> linarith

end Exciton.Cold
