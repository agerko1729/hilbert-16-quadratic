import TieNest261
import SignKey261

/-! In the basis of two tied directions, radial normalization
gives a symmetric homogeneous map. Swapping the basis vectors
selects the chart with damping zeros of opposite signs. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Tie
open Chambers.Affine
open FourCycles (DoubleParams)

structure Sym where
  t : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Sym
variable (p : Sym)
def make : Coeff := ![0,p.a,p.b,1,p.t,0,0,p.c,p.d,0,p.t,1]
def M : Matrix2 := ((p.t,0),(1,1))
def shift : Plane := (p.d-p.c/p.t,p.c/p.t)
def E := p.c*(p.c-p.t*p.d)
def B := p.t+1-2/p.t
def q := 1/p.t
def C := 1/p.t-p.t

def shape : Offset.Raw :=
  let x := p.shift.1
  let y := p.shift.2
  let A := p.a+p.c/p.t
  let Z := p.t*p.b+p.d-A
  ⟨p.q,p.B,p.C,A-2*p.q*x-p.B*y,Z-p.B*x-2*p.C*y,
   p.q*x^2+p.B*x*y+p.C*y^2-A*x-Z*y,p.E/p.t^2⟩

set_option maxHeartbeats 700000 in
theorem rewrite (ht : p.t ≠ 0) : Pushes p.M p.shift p.make p.shape.make := by
  constructor
  · simpa [M,determinant,wedge] using ht
  intro z
  simp only [ext_apply,pairH]
  ext <;> simp [shape,M,shift,make,Offset.Raw.make,act,hom,C,B,q,E] <;> field_simp <;> ring

theorem hyper (ht : p.t < -1) (hk : p.t+2 ≠ 0) (he : p.E < 0) : 0 < p.shape.N := by
  have hn : p.t ≠ 0 := by linarith
  have hr : p.shape.N = (p.t+2)^2*((p.t-1)*p.E)/p.t^4 := by
    simp [Offset.Raw.N,shape,q,B]
    field_simp
    ring
  rw [hr]
  have h : 0 < (p.t-1)*p.E := mul_pos_of_neg_of_neg (by linarith) he
  positivity

theorem ok (ht : p.t < -1) (hk : p.t+2 ≠ 0) (he : p.E < 0) {s : ℝ} (hs : s ≠ 0) :
    Shape (p.shape.target s) := by
  have hn : p.t ≠ 0 := by linarith
  have hz : p.t-1 ≠ 0 := by linarith
  have ha : 1+2*p.q = (p.t+2)/p.t := by unfold q; field_simp
  have hb : p.B = (p.t-1)*(p.t+2)/p.t := by unfold B; field_simp; ring
  have hq : p.q < 0 := one_div_neg.mpr (by linarith)
  have hq' : -1 < p.q := (lt_div_iff_of_neg (by linarith : p.t < 0)).mpr (by linarith)
  have hK : -s^2*p.shape.N < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hs)) (p.hyper ht hk he)
  have h₂ : 1+2*p.q ≠ 0 := ha.trans_ne (div_ne_zero hk hn)
  refine ⟨⟨⟨hK,hq.ne,(hq.trans zero_lt_one).ne,hq'.ne',h₂⟩⟩,hq,?_⟩
  change (1-p.q)*(p.C/p.B^2)+p.q*(1+p.q)/(1+2*p.q)^2=0
  rw [ha,hb]
  unfold q C
  field_simp
  ring

theorem thin (ht : p.t < -1) (hk : p.t+2 ≠ 0) (he : p.E < 0) (hf : p.make ∈ U) :
    ¬wide p.make 0 := by
  have hn : p.t ≠ 0 := by linarith
  have h := p.rewrite hn
  have hw : p.shift.2 ≠ 0 := div_ne_zero (left_ne_zero_of_mul he.ne) hn
  intro hl
  apply raw p.shape (p.hyper ht hk he) (h.regular.mpr hf) hw (fun s hs => p.ok ht hk he hs)
  unfold wide at hl ⊢
  rwa [h.sizes_eq,act_zero,zero_add] at hl

end Sym
end Chambers.Tie
