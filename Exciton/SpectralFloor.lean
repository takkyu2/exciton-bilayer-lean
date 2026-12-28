module

public import Exciton.Band

/-! The exact lowest projector and a strictly positive gap on its orthogonal complement. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {W : Matrix J I ℂ}

structure FloorSpace (hv : V.IsHermitian) (W : Matrix J I ℂ) : Prop where
  orth : Wᴴ * W = 1
  first : V * W = bottom hv • W
  spans : ∀ v : J → ℂ, V *ᵥ v = bottom hv • v → W *ᵥ (Wᴴ *ᵥ v) = v

theorem frame_floor (h : Connected g U) (hs : Alternating g L) (hsz : Lᶜ.card ≤ L.card) :
    FloorSpace (atHalf_hermitian g U) (frame h L) :=
  ⟨frame_unit h L,frame_first h hs,fun _ => frame_complete h hs hsz⟩

def shifted (hv : V.IsHermitian) := V - bottom hv • (1 : Mat J)

def plusFloor (hv : V.IsHermitian) (W : Matrix J I ℂ) := shifted hv + W * Wᴴ

variable {hv : V.IsHermitian}

theorem shifted_hermitian (hv : V.IsHermitian) : (shifted hv).IsHermitian := by
  simp [shifted,IsHermitian,hv.eq]

omit [DecidableEq I] in
theorem plusFloor_hermitian (hv : V.IsHermitian) (W : Matrix J I ℂ) : (plusFloor hv W).IsHermitian := by
  simp [plusFloor,IsHermitian,(shifted_hermitian hv).eq]

theorem FloorSpace.killed (h : FloorSpace hv W) : shifted hv * W = 0 := by
  rw [shifted,Matrix.sub_mul,h.first,Matrix.smul_mul,Matrix.one_mul,sub_self]

theorem FloorSpace.plus (h : FloorSpace hv W) : plusFloor hv W * W = W := by
  rw [plusFloor,Matrix.add_mul,h.killed,zero_add,Matrix.mul_assoc,h.orth,Matrix.mul_one]

theorem FloorSpace.strict [Nonempty J] (h : FloorSpace hv W) : (plusFloor hv W).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (plusFloor_hermitian ..)
  intro w hw
  have hp : 0 ≤ star w ⬝ᵥ shifted hv *ᵥ w := (lowest_psd hv).dotProduct_mulVec_nonneg w
  have he : star w ⬝ᵥ plusFloor hv W *ᵥ w =
      star w ⬝ᵥ shifted hv *ᵥ w + star (Wᴴ *ᵥ w) ⬝ᵥ (Wᴴ *ᵥ w) := by
    rw [plusFloor,add_mulVec,dotProduct_add,inner_shift,mulVec_mulVec]
  rw [he]
  have hq := dotProduct_star_self_nonneg (Wᴴ *ᵥ w)
  refine lt_of_le_of_ne (add_nonneg hp hq) ?_
  intro hz
  have h₁ := lowest_null hv w (show star w ⬝ᵥ shifted hv *ᵥ w ≤ 0 from
    (le_add_of_nonneg_right hq).trans hz.ge)
  have h₂ := dotProduct_star_self_eq_zero.mp (le_antisymm
    ((le_add_of_nonneg_left hp).trans hz.ge) hq)
  apply hw
  rw [← h.spans w h₁,h₂,mulVec_zero]

def bandGap (hv : V.IsHermitian) (W : Matrix J I ℂ) := bottom (plusFloor_hermitian hv W)

theorem FloorSpace.gap_pos [Nonempty J] (h : FloorSpace hv W) : 0 < bandGap hv W := by
  obtain ⟨w,hw,he⟩ := choose_ground (plusFloor_hermitian hv W)
  have ht := (Complex.pos_iff.mp (h.strict.dotProduct_mulVec_pos hw)).1
  rw [he,dotProduct_smul,Complex.smul_re,smul_eq_mul] at ht
  exact pos_of_mul_pos_left ht (weight_pos hw).le

theorem FloorSpace.gap [Nonempty J] (h : FloorSpace hv W) :
    (shifted hv - bandGap hv W • (1 - W * Wᴴ)).PosSemidef := by
  let Q : Mat J := 1 - W * Wᴴ
  have ha : Qᴴ = Q := by simp [Q]
  have hq : Q * W = 0 := by
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h.orth,Matrix.mul_one,sub_self]
  have hk : Wᴴ * Q = 0 := by
    simpa only [conjTranspose_mul,ha,conjTranspose_zero] using congrArg Matrix.conjTranspose hq
  have hl : Q * Q = Q := by
    calc
      Q * Q = Q * (1 - W * Wᴴ) := rfl
      _ = Q := by rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hq,Matrix.zero_mul,sub_zero]
  have hf : plusFloor hv W * Q = shifted hv := by
    rw [plusFloor,Matrix.add_mul,Matrix.mul_assoc,hk,Matrix.mul_zero,add_zero]
    unfold Q
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h.killed,Matrix.zero_mul,sub_zero]
  have hf' : Q * plusFloor hv W = shifted hv := by
    simpa only [conjTranspose_mul,ha,(plusFloor_hermitian hv W).eq,(shifted_hermitian hv).eq]
      using congrArg Matrix.conjTranspose hf
  have hs := (lowest_psd (plusFloor_hermitian hv W)).conjTranspose_mul_mul_same Q
  rw [ha,Matrix.mul_sub Q (plusFloor hv W),Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    hl,Matrix.mul_assoc Q (plusFloor hv W),hf,← hf',← Matrix.mul_assoc Q Q,hl,hf'] at hs
  exact hs

end Magnet

end Exciton
