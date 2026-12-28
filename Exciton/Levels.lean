module

public import Exciton.Quiet

/-! Two distinct eigenvectors cannot both be within 1/2000 of the absolute spectral minimum. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {J I : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {K : Op I} {V : Matrix J (Finset I) ℂ} {e : J → ℝ} {i j : J}

def transition (V : Matrix J (Finset I) ℂ) (i j : J) : Op I →ₗ[ℂ] ℂ where
  toFun A := (V * A * Vᴴ) i j
  map_add' A B := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' z A := by simp [Matrix.mul_smul,Matrix.smul_mul]

omit [DecidableEq J] [DecidableEq I] [Fintype J] in
theorem transition_apply (V : Matrix J (Finset I) ℂ) (i j : J) (A : Op I) :
    transition V i j A = (V * A * Vᴴ) i j := rfl

theorem outside (h : K.IsHermitian) (hv : V*Vᴴ = 1)
    (ht : Through V (diagonal fun i => (e i:ℂ)) K) (hne : i ≠ j)
    (hi : -(1/2000:ℝ) ≤ e i) (hj : -(1/2000:ℝ) ≤ e j) :
    Ends K (transition V i j) := by
  let d (t : ℝ) (i : J) := (Real.exp (t*e i):ℂ)
  have he (t : ℝ) : V * exp (t • K) = diagonal (d t) * V := by
    have hg := (ht.real t).exp
    rw [Through,← diagonal_smul,exp_entries] at hg
    simpa only [d,Pi.smul_apply,Complex.ofReal_exp,Complex.ofReal_mul,Complex.real_smul] using hg.symm
  have hr (t : ℝ) : exp (t • K) * Vᴴ = Vᴴ * diagonal (d t) := by
    have hx := congrArg Matrix.conjTranspose (he t)
    have hh : (diagonal (d t))ᴴ = diagonal (d t) := by
      ext x y
      by_cases hx : x = y
      · subst x; simp [d,-Complex.ofReal_exp]
      simp [hx,Ne.symm hx]
    rw [conjTranspose_mul,conjTranspose_mul,(h.smul (by simp [IsSelfAdjoint])).exp.eq,hh] at hx
    exact hx
  have hp (k : J) (hk : -(1/2000:ℝ) ≤ e k) : 1 ≤ 2 * ‖d 1000 k‖ := by
    unfold d
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1000*e k)]
  constructor
  · intro t
    rw [transition_apply,he,Matrix.mul_assoc,hv,mul_one,diagonal_apply_ne _ hne]
  · intro A
    rw [transition_apply,transition_apply,← Matrix.mul_assoc V,he,Matrix.mul_assoc (diagonal _),
      Matrix.mul_assoc (diagonal _),diagonal_mul,norm_mul,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (hp _ hi)
  intro A
  rw [transition_apply,transition_apply,← Matrix.mul_assoc V,Matrix.mul_assoc (V * A),hr,
    ← Matrix.mul_assoc,mul_diagonal,norm_mul,mul_comm _ ‖d 1000 j‖,← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (hp _ hj)

theorem separate (h : (-K).IsHermitian) (hg : Gap K) (hv : V * Vᴴ = 1)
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
  have hz := hm.vanish (hg.offset _) he (Vᴴ * X * V)
  rw [transition_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,one_mul,Matrix.mul_assoc,
    hv,mul_one] at hz
  simp [X] at hz

def Isolated {H : Mat J} (h : H.IsHermitian) (g : ℝ) :=
  ∀ i j, h.eigenvalues i < bottom h + g → h.eigenvalues j < bottom h + g → i = j

theorem isolation {H : Mat J} (h : (-K).IsHermitian) (hg : Gap K) (hH : H.IsHermitian)
    (hv : V * Vᴴ = 1) (c : ℝ) (ht : Through V (-H + c • (1:Mat J)) K)
    (he : bottom hH = bottom h + c) : Isolated hH (1/2000) := by
  let W := hH.eigenvectorUnitary.val
  let D := diagonal fun i => (hH.eigenvalues i:ℂ)
  have hl : Wᴴ * W = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hh : H = W * D * Wᴴ := hH.spectral_theorem
  have hi : Through Wᴴ D H := by
    rw [Through,hh,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,one_mul]
  have hj : Through Wᴴ (diagonal fun i => ((-hH.eigenvalues i+c:ℝ):ℂ)) (-H+c • 1) := by
    convert hi.neg.add ((Through.one (V := Wᴴ)).real c) using 1
    ext i j
    by_cases hij : i = j <;> simp [hij,D,Complex.real_smul]
  have hk : Through (Wᴴ*V) (diagonal fun i => ((-hH.eigenvalues i+c:ℝ):ℂ)) K := by
    rw [Through,← Matrix.mul_assoc,hj,Matrix.mul_assoc,ht,← Matrix.mul_assoc]
  have hr : Wᴴ * V * (Wᴴ * V)ᴴ = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc V,hv,one_mul,hl]
  intro i j hx hy
  exact separate h hg hr hk (by linarith) (by linarith)

end Exciton.Cold
